"""
Motor de balanceo de territorios (API para Google Sheets).

Flujo:
  1. Apps Script hace POST /optimizar con el token OAuth del usuario y la
     configuración (ID de la hoja, carpeta de mapas, dominio, celda de estado).
  2. La API responde de inmediato (202) y calcula en segundo plano.
  3. El avance y el resultado se escriben en la celda de estado de "Summary"
     y se pueden consultar en GET /estado.

El motor ya no usa un solver MILP: usa una búsqueda local (tabú) que parte de
la asignación actual, respeta la contigüidad y tiene un tiempo máximo. Así
termina en pocos minutos incluso en el plan Free de Render (0.1 CPU).
"""
import io
from html import escape
import os
import re
import threading
import time
import traceback
import uuid
from collections import defaultdict
from datetime import datetime
from zoneinfo import ZoneInfo

import folium
import geopandas as gpd
import gspread
import pandas as pd
from flask import Flask, jsonify, request
from google.oauth2.credentials import Credentials
from googleapiclient.discovery import build
from googleapiclient.errors import HttpError
from googleapiclient.http import MediaFileUpload, MediaIoBaseDownload
from gspread.utils import rowcol_to_a1
from shapely.geometry import Polygon
from shapely.validation import make_valid

app = Flask(__name__)

# ---------------------------------------------------------------------------
# Parámetros (se pueden cambiar con variables de entorno en Render)
# ---------------------------------------------------------------------------
TIEMPO_POR_PROPUESTA = float(os.environ.get("TIEMPO_POR_PROPUESTA", "40"))  # segundos
MAX_ITER_SIN_MEJORA = int(os.environ.get("MAX_ITER_SIN_MEJORA", "1000"))
BUFFER_VECINOS_M = float(os.environ.get("BUFFER_VECINOS_M", "50"))

# Pesos de las tres propuestas (mismos que la versión anterior):
#   w1 = peso de la desviación de shops, w2 = peso de los movimientos.
PROPUESTAS = [
    ("Propuesta 1", 1.0, 0.0),
    ("Propuesta 2", 0.5, 0.5),
    ("Propuesta 3", 0.1, 0.9),
]
# Tolerancia escalonada (igual que el modelo anterior): todas las propuestas deben
# quedar dentro de la tolerancia más baja que se pueda alcanzar.
TOLERANCIAS = [0.10, 0.15, 0.20, 0.25, 0.30, 0.40, 0.50, 0.65, 0.80, 0.99, 1.50, 2.00]
PENALIZACION_TOLERANCIA = 1e7  # costo por cada shop fuera de la tolerancia (prioridad 1)
PENALIZACION_NBH = 1e4         # costo por cada BD extra dentro de un NBH (prioridad 2)
COLUMNAS_NBH = ("NBH", "NBH Updated")  # nombres aceptados para la columna de neighborhood
EPS_MOVIMIENTO = 1e-3  # desempate: en igualdad de balance, prefiere no mover

GRIS_FUERA = "#bdbdbd"
COLORES = [  # paleta Tableau (la misma que usaba matplotlib)
    "#1f77b4", "#ff7f0e", "#2ca02c", "#d62728", "#9467bd",
    "#8c564b", "#e377c2", "#7f7f7f", "#bcbd22", "#17becf",
]

# Estado del trabajo en curso (en memoria; una ejecución a la vez)
_candado = threading.Lock()
_estado = {"id": None, "estado": "inactivo", "mensaje": "Sin ejecuciones desde el último reinicio."}


class ErrorUsuario(Exception):
    """Error causado por datos o selección en la hoja; se muestra tal cual al usuario."""


def codigo_http(e):
    """Código HTTP de un error de la API de Google (o None)."""
    try:
        return int(e.resp.status)
    except Exception:
        return None


def motivo_http(e):
    """Texto corto del error de la API de Google."""
    try:
        return str(e.reason or e)[:160]
    except Exception:
        return str(e)[:160]


# ===========================================================================
# MOTOR DE BALANCEO (funciones puras, sin dependencias de Google)
# ===========================================================================
def contar_componentes(conjunto, vecinos):
    """Número de componentes conexas de 'conjunto' usando el grafo 'vecinos'."""
    pendientes = set(conjunto)
    n = 0
    while pendientes:
        n += 1
        pila = [pendientes.pop()]
        while pila:
            a = pila.pop()
            for v in vecinos.get(a, ()):
                if v in pendientes:
                    pendientes.remove(v)
                    pila.append(v)
    return n


def componentes(conjunto, vecinos):
    """Lista de componentes conexas (cada una como set) de 'conjunto'."""
    pendientes = set(conjunto)
    salida = []
    while pendientes:
        inicio = pendientes.pop()
        comp, pila = {inicio}, [inicio]
        while pila:
            a = pila.pop()
            for v in vecinos.get(a, ()):
                if v in pendientes:
                    pendientes.remove(v)
                    comp.add(v)
                    pila.append(v)
        salida.append(comp)
    return salida


def area_mas_grande(candidatas, shops, orden):
    """Área con más shops; en empate, la que aparece primero en la tabla (como el modelo original)."""
    return min(candidatas, key=lambda a: (-shops[a], orden[a]))


def definir_raices(areas, shops, bd_actual, elegibles, escenario, bd_nuevo=None):
    """
    Nodo raíz (regla del modelo original). Solo aplica en New Hire y Termination:
      - Cada BD que se queda conserva su área con más shops.
      - New Hire: el BD nuevo arranca con el área más grande del BD con más shops,
        y ese BD pasa a tener como raíz su segunda área más grande.
    En 'Distribution with current HC' no hay raíces.
    """
    if escenario not in ("New Hire", "Termination"):
        return {}
    orden = {a: i for i, a in enumerate(areas)}
    por_bd = defaultdict(list)
    for a in areas:
        por_bd[bd_actual[a]].append(a)
    raices = {}
    for b in elegibles:
        if b == bd_nuevo or not por_bd.get(b):
            continue
        raices[b] = area_mas_grande(por_bd[b], shops, orden)
    if bd_nuevo is not None:
        cargas = {b: sum(shops[a] for a in por_bd[b]) for b in elegibles if b != bd_nuevo and por_bd.get(b)}
        sobrado = max(cargas, key=lambda b: (cargas[b], b))
        areas_sobrado = sorted(por_bd[sobrado], key=lambda a: (-shops[a], orden[a]))
        raices[bd_nuevo] = areas_sobrado[0]
        if len(areas_sobrado) > 1:
            raices[sobrado] = areas_sobrado[1]
        else:
            raise ErrorUsuario(f"New Hire: '{sobrado}' tiene una sola área y no se le puede quitar.")
    return raices


def preparar_asignacion_inicial(areas, shops, vecinos, bd_actual, elegibles, centroides,
                                raices, bd_nuevo=None):
    """
    Parte de la asignación actual y la deja válida para la bolsa de BDs elegibles:
      - Cada raíz queda asignada a su BD.
      - New Hire: si quitarle la raíz al BD donante parte su territorio, los pedazos
        que quedan separados de la raíz del donante pasan al BD nuevo (tocan la raíz
        del BD nuevo, así que ambos territorios quedan contiguos).
      - Las áreas de un BD que sale (Termination) o sin BD se reparten entre los BDs
        vecinos, empezando por la frontera y prefiriendo al BD con menos shops.
    Devuelve (asignacion, avisos).
    """
    avisos = []
    elegibles_set = set(elegibles)
    target = sum(shops[a] for a in areas) / len(elegibles)
    asig = {a: (bd_actual[a] if bd_actual[a] in elegibles_set else None) for a in areas}

    # 1) Raíces y semilla del BD nuevo
    if bd_nuevo is not None:
        semilla = raices[bd_nuevo]
        donante = asig[semilla]
        miembros_d = {a for a in areas if asig[a] == donante}
        comp_original = next(c for c in componentes(miembros_d, vecinos) if semilla in c)
        asig[semilla] = bd_nuevo
        pedazos = componentes(comp_original - {semilla}, vecinos)
        raiz_d = raices.get(donante)
        for pedazo in pedazos:
            if raiz_d in pedazo:
                continue
            if raiz_d not in comp_original and pedazo is max(pedazos, key=lambda p: sum(shops[a] for a in p)):
                continue  # la raíz del donante está en otro fragmento: conserva el pedazo más grande
            for a in pedazo:
                asig[a] = bd_nuevo
    for b, r in raices.items():
        asig[r] = b

    carga = defaultdict(float)
    for a in areas:
        if asig[a] is not None:
            carga[asig[a]] += shops[a]

    # 2) Repartir áreas huérfanas por adyacencia (de la frontera hacia adentro)
    huerfanas = {a for a in areas if asig[a] is None}
    while huerfanas:
        mejor = None
        for a in huerfanas:
            cands = {asig[v] for v in vecinos.get(a, ()) if asig.get(v) is not None}
            for q in cands:
                clave = (carga[q] - target, q, a)  # el BD más por debajo del target
                if mejor is None or clave < mejor[0]:
                    mejor = (clave, a, q)
        if mejor is None:
            break
        _, a, q = mejor
        asig[a] = q
        carga[q] += shops[a]
        huerfanas.discard(a)

    # 3) Las que no tocan ningún territorio: al BD con el área asignada más cercana
    if huerfanas:
        asignadas = [b for b in areas if asig[b] is not None]
        for a in sorted(huerfanas):
            q = None
            if centroides.get(a) is not None:
                cercana = min(
                    (b for b in asignadas if centroides.get(b) is not None),
                    key=lambda b: centroides[a].distance(centroides[b]),
                    default=None,
                )
                q = asig[cercana] if cercana is not None else None
            if q is None:
                q = min(elegibles, key=lambda b: carga[b])
            asig[a] = q
            carga[q] += shops[a]
        avisos.append(f"{len(huerfanas)} área(s) sin vecinos se asignaron por cercanía")

    return asig, avisos


class Balanceador:
    """
    Búsqueda tabú sobre la asignación de áreas a BDs.
    Prioridades del costo (de mayor a menor):
      1. Tolerancia de shops (cada shop fuera de target*(1±tol) cuesta muchísimo).
      2. NBH: cada BD extra dentro de un mismo NBH (1 BD por NBH es lo ideal).
      3. Pesos de la propuesta: desviación de shops (w1) contra movimientos (w2).
    Reglas duras: contigüidad (ningún territorio se parte más de lo que ya estaba),
    las raíces y las áreas sin polígono no se mueven, ningún BD se queda vacío.
    """

    def __init__(self, areas, shops, vecinos, bd_original, elegibles, fijas, sin_costo, nbh=None):
        self.areas = list(areas)
        self.shops = shops
        self.vecinos = vecinos
        self.bd_original = bd_original
        self.elegibles = list(elegibles)
        self.fijas = set(fijas)          # áreas que nunca se mueven (raíces, sin polígono)
        self.sin_costo = set(sin_costo)  # áreas cuyo cambio no cuenta como movimiento
        # NBH por área; las áreas sin NBH no entran en la regla
        self.nbh = {a: g for a, g in (nbh or {}).items() if g}
        self.target = sum(shops[a] for a in self.areas) / len(self.elegibles)

    # -- métricas ---------------------------------------------------------
    def movimientos(self, asig):
        return sum(
            1 for a in self.areas
            if a not in self.sin_costo and asig[a] != self.bd_original[a]
        )

    def cargas(self, asig):
        c = {b: 0.0 for b in self.elegibles}
        for a in self.areas:
            c[asig[a]] += self.shops[a]
        return c

    def bds_por_nbh(self, asig):
        grupos = defaultdict(set)
        for a, g in self.nbh.items():
            grupos[g].add(asig[a])
        return {g: len(bds) for g, bds in grupos.items()}

    def resumen(self, asig):
        c = self.cargas(asig)
        t = self.target
        desv_max = max(abs(v - t) for v in c.values()) / t if t else 0.0
        # solo cuenta áreas con vecinos (las aisladas no pueden ser contiguas)
        conectables = [a for a in self.areas if self.vecinos.get(a)]
        discontinuos = [
            b for b in self.elegibles
            if contar_componentes({a for a in conectables if asig[a] == b}, self.vecinos) > 1
        ]
        return {
            "desviacion_max": desv_max,
            "movimientos": self.movimientos(asig),
            "cargas": c,
            "bds_discontinuos": discontinuos,
            "bds_por_nbh": self.bds_por_nbh(asig),
        }

    # -- búsqueda ---------------------------------------------------------
    def resolver(self, inicial, w1, w2, previas=(), tiempo_max=40.0, max_sin_mejora=200,
                 tolerancia=None, usar_nbh=True):
        """
        Devuelve la mejor asignación encontrada (distinta a las 'previas') o None.
        Movimiento permitido: pasar un área al BD de un área vecina, si el área no es
        fija, el BD de origen no se queda vacío y su territorio no se parte en más pedazos.
        """
        inicio = time.monotonic()
        w_mov = 2.0 * w2 + EPS_MOVIMIENTO  # mismo peso que el modelo anterior (2 por área movida)
        t = self.target
        nbh = self.nbh if usar_nbh else {}
        asig = dict(inicial)
        miembros = defaultdict(set)
        for a in self.areas:
            miembros[asig[a]].add(a)
        carga = self.cargas(asig)
        comps = {b: contar_componentes(miembros[b], self.vecinos) for b in self.elegibles}
        previas = {tuple(p[a] for a in self.areas) for p in previas}
        # cuántas áreas de cada NBH tiene cada BD
        en_nbh = defaultdict(lambda: defaultdict(int))
        areas_nbh = defaultdict(list)
        for a in self.areas:
            g = nbh.get(a)
            if g is not None:
                en_nbh[g][asig[a]] += 1
                areas_nbh[g].append(a)

        limite = tolerancia * t if tolerancia is not None else float("inf")

        def exceso(d):
            return PENALIZACION_TOLERANCIA * max(0.0, d - limite)

        def costo_total():
            d = [abs(carga[b] - t) for b in self.elegibles]
            extras_nbh = sum(sum(1 for n in cnt.values() if n > 0) - 1 for cnt in en_nbh.values())
            return (sum(exceso(x) for x in d)
                    + PENALIZACION_NBH * extras_nbh
                    + w1 * (sum(d) + max(d))
                    + w_mov * self.movimientos(asig))

        costo = costo_total()
        mejor, mejor_costo = None, float("inf")
        clave = tuple(asig[a] for a in self.areas)
        if clave not in previas:
            mejor, mejor_costo = dict(asig), costo

        tenure = max(5, len(self.areas) // 10)
        tabu_hasta = defaultdict(int)
        movibles = [a for a in self.areas if a not in self.fijas and self.vecinos.get(a)]
        it = ultima_mejora = 0

        while time.monotonic() - inicio < tiempo_max and it - ultima_mejora < max_sin_mejora:
            it += 1
            candidatos = []
            desv_ind = {b: abs(carga[b] - t) for b in self.elegibles}
            max_actual = max(desv_ind.values())

            def evaluar(grupo, p, q):
                """Cambio de costo al pasar las áreas 'grupo' (todas de p) al BD q."""
                s = sum(self.shops[a] for a in grupo)
                nueva_p, nueva_q = abs(carga[p] - s - t), abs(carga[q] + s - t)
                nuevo_max = max(nueva_p, nueva_q, max(
                    (v for b, v in desv_ind.items() if b != p and b != q), default=0.0))
                d_tol = (exceso(nueva_p) - exceso(desv_ind[p])
                         + exceso(nueva_q) - exceso(desv_ind[q]))
                d_dev = nueva_p - desv_ind[p] + nueva_q - desv_ind[q] + nuevo_max - max_actual
                # NBH: p sale del NBH si se va su última área ahí; q entra si no tenía ninguna
                quita = defaultdict(int)
                for a in grupo:
                    if a in nbh:
                        quita[nbh[a]] += 1
                d_nbh = sum((1 if en_nbh[g][q] == 0 else 0) - (1 if en_nbh[g][p] == n else 0)
                            for g, n in quita.items())
                # salir del BD original suma 1 movimiento; volver a él resta 1
                d_mov = sum((1 if self.bd_original[a] == p else 0) - (1 if self.bd_original[a] == q else 0)
                            for a in grupo if a not in self.sin_costo)
                return d_tol + PENALIZACION_NBH * d_nbh + w1 * d_dev + w_mov * d_mov

            # (a) mover un área al BD de un área vecina
            for a in movibles:
                p = asig[a]
                if len(miembros[p]) <= 1:
                    continue
                destinos = {asig[v] for v in self.vecinos[a]}
                destinos.discard(p)
                for q in destinos:
                    candidatos.append((evaluar((a,), p, q), a, q, p, (a,)))

            # (b) mover en bloque todas las áreas que p tiene en un NBH compartido al
            #     otro BD de ese NBH (así un NBH puede quedar con un solo BD)
            for g, cnt in en_nbh.items():
                bds_g = [b for b, n in cnt.items() if n > 0]
                if len(bds_g) < 2:
                    continue
                for p in bds_g:
                    grupo = tuple(a for a in areas_nbh[g] if asig[a] == p)
                    if len(grupo) < 2 or len(grupo) >= len(miembros[p]) or any(a in self.fijas for a in grupo):
                        continue  # los bloques de 1 área ya están en (a)
                    for q in bds_g:
                        if q != p:
                            candidatos.append((evaluar(grupo, p, q), grupo[0], q, p, grupo))
            if not candidatos:
                break
            candidatos.sort(key=lambda c: (c[0], c[1], c[2], len(c[4])))

            elegido = None
            for delta, _, q, p, grupo in candidatos:
                aspiracion = costo + delta < mejor_costo - 1e-9
                if not aspiracion and any(tabu_hasta[a] > it for a in grupo):
                    continue
                resto_p = miembros[p].difference(grupo)
                c_p = contar_componentes(resto_p, self.vecinos)
                if c_p > comps[p]:
                    continue  # partiría el territorio del BD de origen
                c_q = contar_componentes(miembros[q].union(grupo), self.vecinos)
                if c_q > comps[q]:
                    continue  # el bloque quedaría separado del territorio del BD destino
                elegido = (delta, p, q, grupo, c_p, c_q)
                break
            if elegido is None:
                break

            delta, p, q, grupo, c_p, c_q = elegido
            for a in grupo:
                s = self.shops[a]
                asig[a] = q
                miembros[p].discard(a)
                miembros[q].add(a)
                carga[p] -= s
                carga[q] += s
                g = nbh.get(a)
                if g is not None:
                    en_nbh[g][p] -= 1
                    en_nbh[g][q] += 1
                tabu_hasta[a] = it + tenure
            comps[p] = c_p
            comps[q] = c_q
            costo += delta

            if costo < mejor_costo - 1e-9:
                clave = tuple(asig[a2] for a2 in self.areas)
                if clave not in previas:
                    mejor, mejor_costo = dict(asig), costo
                    ultima_mejora = it

        return mejor


# ===========================================================================
# LECTURA DE KML Y GEOMETRÍA
# ===========================================================================
def solo_digitos(x):
    return re.sub(r"[^0-9]", "", str(x))


def leer_kml(contenido):
    bloques = re.split(r"<[Pp]lacemark>", contenido)
    datos = []
    for bloque in bloques[1:]:
        m_id = re.search(r'<Data name="bd_area_id">\s*<value>(.*?)</value>', bloque, re.IGNORECASE | re.DOTALL)
        m_nom = re.search(r'<Data name="bd_area_name">\s*<value>(.*?)</value>', bloque, re.IGNORECASE | re.DOTALL)
        if not m_nom:
            m_nom = re.search(r"<name>(.*?)</name>", bloque, re.IGNORECASE)
        clean_id = solo_digitos(m_id.group(1)) if m_id else ""
        clean_name = solo_digitos(m_nom.group(1)) if m_nom else ""
        nombre = re.sub(r"<!\[CDATA\[|\]\]>", "", m_nom.group(1)).strip() if m_nom else ""
        coords = []
        m_coords = re.search(r"<coordinates>(.*?)</coordinates>", bloque, re.IGNORECASE | re.DOTALL)
        if m_coords:
            for par in m_coords.group(1).strip().split():
                partes = par.split(",")
                if len(partes) >= 2:
                    try:
                        coords.append((float(partes[0]), float(partes[1])))
                    except ValueError:
                        pass
        if len(coords) >= 3 and (clean_id or clean_name):
            if coords[0] != coords[-1]:
                coords.append(coords[0])
            datos.append({"KML_ID": clean_id, "KML_Name_Num": clean_name, "KML_Nombre": nombre,
                          "geometry": Polygon(coords)})
    if not datos:
        raise ErrorUsuario("El KML no tiene polígonos válidos.")
    return gpd.GeoDataFrame(datos, crs="EPSG:4326")


def cruzar_kml(gdf_kml, df):
    """
    Une polígonos con las áreas de la hoja por ID; si no cruza nada, por número del nombre.
    Devuelve (áreas cruzadas, polígonos del KML que no están en la tabla).
    """
    gdf_kml = gdf_kml.copy()
    gdf_kml["_kml_idx"] = range(len(gdf_kml))
    df = df.copy()
    df["Sheets_ID"] = df["BD Area ID"].map(solo_digitos)
    df["Sheets_Name_Num"] = df["BD Area"].map(solo_digitos) if "BD Area" in df.columns else ""
    gdf = gdf_kml[gdf_kml["KML_ID"] != ""].merge(df, left_on="KML_ID", right_on="Sheets_ID", how="inner")
    if len(gdf) == 0:
        gdf = gdf_kml[gdf_kml["KML_Name_Num"] != ""].merge(
            df, left_on="KML_Name_Num", right_on="Sheets_Name_Num", how="inner")
    gdf = gdf.drop_duplicates(subset="BD Area ID").reset_index(drop=True)
    gdf["geometry"] = gdf["geometry"].apply(lambda g: g if g.is_valid else make_valid(g))
    fuera = gdf_kml[~gdf_kml["_kml_idx"].isin(set(gdf["_kml_idx"]))].copy()
    fuera["geometry"] = fuera["geometry"].apply(lambda g: g if g.is_valid else make_valid(g))
    return gdf, fuera.reset_index(drop=True)


def calcular_vecinos(gdf):
    vecinos = defaultdict(set)
    proy = gdf.to_crs(epsg=3857).reset_index(drop=True)
    buf = proy.geometry.buffer(BUFFER_VECINOS_M)
    sindex = buf.sindex
    ids = proy["BD Area ID"].tolist()
    for i, g in enumerate(buf):
        for j in sindex.query(g, predicate="intersects"):
            j = int(j)
            if j > i:
                vecinos[ids[i]].add(ids[j])
                vecinos[ids[j]].add(ids[i])
    return vecinos


# ===========================================================================
# INTEGRACIÓN CON GOOGLE (Sheets / Drive)
# ===========================================================================
def leer_tabla_summary(hoja):
    valores = hoja.get_all_values()
    fila_enc = next((i for i, fila in enumerate(valores) if "BD Area ID" in [c.strip() for c in fila]), None)
    if fila_enc is None:
        raise ErrorUsuario("No se encontró la columna 'BD Area ID' en Summary.")
    encabezados = [c.strip() for c in valores[fila_enc]]
    columnas = list(dict.fromkeys(encabezados))  # sin repetidos (p. ej. varias celdas vacías)
    for col in ("BD Area ID", "Rs 1", "BD Actual", "Propuesta 1", "Propuesta 2", "Propuesta 3"):
        if col not in encabezados:
            raise ErrorUsuario(f"Falta la columna '{col}' en la tabla de Summary.")
    filas = []
    for i in range(fila_enc + 1, len(valores)):
        fila = valores[i] + [""] * (len(encabezados) - len(valores[i]))
        registro = {}
        for col, val in zip(encabezados, fila):
            registro.setdefault(col, val)  # si un encabezado se repite, gana la primera columna
        registro["_fila_hoja"] = i + 1  # fila real (1-indexada) en la hoja
        filas.append(registro)
    df = pd.DataFrame(filas, columns=columnas + ["_fila_hoja"])
    df["BD Area ID"] = df["BD Area ID"].astype(str).str.strip()
    df = df[(df["BD Area ID"] != "") & (~df["BD Area ID"].str.startswith("#"))]
    df = df.drop_duplicates(subset="BD Area ID").reset_index(drop=True)
    if df.empty:
        raise ErrorUsuario("La tabla de áreas está vacía: revisa los filtros de ciudad/BDL/BDM.")
    df["Rs 1"] = pd.to_numeric(df["Rs 1"].astype(str).str.replace(",", "", regex=False),
                               errors="coerce").fillna(0)
    df["BD Actual"] = df["BD Actual"].astype(str).str.strip()
    df.loc[df["BD Actual"].str.startswith("#"), "BD Actual"] = ""
    return df, fila_enc + 1, encabezados  # fila de encabezados 1-indexada


def descargar_kml(drive, url):
    m = re.search(r"/d/([a-zA-Z0-9_-]+)", url or "") or re.search(r"[?&]id=([a-zA-Z0-9_-]+)", url or "")
    if not m:
        raise ErrorUsuario("El link del KML en H3 no es válido (elige la ciudad otra vez).")
    try:
        req = drive.files().get_media(fileId=m.group(1), supportsAllDrives=True)
        buffer = io.BytesIO()
        bajada = MediaIoBaseDownload(buffer, req)
        listo = False
        while not listo:
            _, listo = bajada.next_chunk()
    except HttpError as e:
        if codigo_http(e) in (403, 404):
            raise ErrorUsuario("Tu cuenta no tiene acceso al KML de esta ciudad (link en H3). "
                               "Pide al dueño del archivo que lo comparta contigo o con el dominio.")
        raise
    return buffer.getvalue().decode("utf-8", errors="replace")


def generar_mapa(gdf, propuestas, colores, fuera=None):
    """
    gdf: áreas de la tabla (columnas 'BD Area', 'BD Area ID', 'Rs 1', 'NBH', 'BD Actual' y propuestas).
    fuera: polígonos del KML que no están en la tabla (se dibujan en gris).
    """
    centro = gdf.geometry.union_all().centroid
    m = folium.Map(
        location=[centro.y, centro.x], zoom_start=12,
        tiles="https://{s}.basemaps.cartocdn.com/light_all/{z}/{x}/{y}{r}.png",
        attr="&copy; OpenStreetMap contributors &copy; CARTO",
    )
    if fuera is not None and len(fuera):
        fg = folium.FeatureGroup(name="Áreas fuera del filtro", show=True)
        for _, row in fuera.iterrows():
            nombre = row.get("KML_Nombre") or row.get("KML_ID") or "sin nombre"
            folium.GeoJson(
                row["geometry"],
                style_function=lambda _x: {"fillColor": GRIS_FUERA, "color": "white",
                                           "weight": 1, "fillOpacity": 0.5},
                tooltip=f"<b>Fuera del filtro:</b> {escape(str(nombre))}",
            ).add_to(fg)
        fg.add_to(m)
    capas = [("Estado Actual", "BD Actual", False)] + [(n, n, i == 0) for i, n in enumerate(propuestas)]
    for nombre_capa, columna, visible in capas:
        fg = folium.FeatureGroup(name=nombre_capa, show=visible)
        for _, row in gdf.iterrows():
            bd = row.get(columna) or "Sin Asignar"
            nombre_area = row.get("BD Area") or row["BD Area ID"]
            tooltip = f"<b>Área:</b> {escape(str(nombre_area))}<br>"
            if row.get("NBH"):
                tooltip += f"<b>NBH:</b> {escape(str(row['NBH']))}<br>"
            tooltip += (f"<b>Shops:</b> {int(row['Rs 1'])}<br>"
                        f"<b>{nombre_capa}:</b> {escape(str(bd))}")
            folium.GeoJson(
                row["geometry"],
                style_function=lambda _x, c=colores.get(bd, "#000000"): {
                    "fillColor": c, "color": "white", "weight": 1.5, "fillOpacity": 0.7},
                tooltip=tooltip,
            ).add_to(fg)
        fg.add_to(m)
    folium.LayerControl().add_to(m)
    leyenda = ('<div style="position: fixed; top: 150px; right: 10px; max-height: 400px; overflow-y: auto;'
               ' border:2px solid grey; z-index:9999; font-size:14px; background-color:white; padding:10px;">'
               "<b>Owner Legend</b><br>")
    items = list(colores.items())
    if fuera is not None and len(fuera):
        items.append(("Fuera del filtro", GRIS_FUERA))
    for bd, c in items:
        leyenda += (f'<div style="margin-bottom:3px;"><i style="background:{c};width:15px;height:15px;'
                    f'float:left;margin-right:5px;border:1px solid black;"></i>{escape(bd)}</div>')
    m.get_root().html.add_child(folium.Element(leyenda + "</div>"))
    return m


def ejecutar_trabajo(job_id, token, cfg):
    """Corre todo el proceso en segundo plano y reporta en la celda de estado."""
    zona = ZoneInfo(cfg["zonaHoraria"])
    hora = lambda: datetime.now(zona).strftime("%d/%m %H:%M")  # noqa: E731
    hoja = None
    celda = cfg["celdaEstado"]

    def avisar(texto):
        _estado["mensaje"] = texto
        if hoja is not None:
            try:
                hoja.update_acell(celda, texto)
            except Exception:  # el estado es informativo; no detiene el proceso
                print("No se pudo escribir el estado en la hoja:\n", traceback.format_exc())

    try:
        creds = Credentials(token)
        gc = gspread.authorize(creds)
        drive = build("drive", "v3", credentials=creds, cache_discovery=False)
        try:
            libro = gc.open_by_key(cfg["spreadsheetId"])
            hoja = libro.worksheet("Summary")
        except (gspread.exceptions.APIError, gspread.exceptions.SpreadsheetNotFound,
                gspread.exceptions.WorksheetNotFound, PermissionError) as e:
            raise ErrorUsuario(f"No se pudo abrir la hoja 'Summary' con tu cuenta ({str(e)[:120]}).")
        avisar(f"⏳ 1/5 Leyendo datos… (inició {hora()})")

        escenario = (hoja.acell("B10").value or "").strip()
        bd_implicado = (hoja.acell("C10").value or "").strip()
        ciudad = (hoja.acell("C5").value or "").strip() or "General"
        kml_url = hoja.acell("H3").value
        df, fila_enc, encabezados = leer_tabla_summary(hoja)

        bds_actuales = sorted({b for b in df["BD Actual"] if b})
        if not bds_actuales:
            raise ErrorUsuario("Ninguna área tiene 'BD Actual'.")
        bd_nuevo = bd_baja = None
        if escenario == "New Hire":
            if not bd_implicado or bd_implicado.startswith("Escribe") or bd_implicado.startswith("Introduce"):
                raise ErrorUsuario("Escenario New Hire: escribe el usuario del BD nuevo en C10.")
            if bd_implicado in bds_actuales:
                raise ErrorUsuario(f"'{bd_implicado}' ya tiene áreas; para New Hire usa un usuario nuevo.")
            bd_nuevo = bd_implicado
            elegibles = bds_actuales + [bd_nuevo]
        elif escenario == "Termination":
            if bd_implicado not in bds_actuales:
                raise ErrorUsuario("Escenario Termination: selecciona en C10 un BD de la tabla.")
            if len(bds_actuales) < 2:
                raise ErrorUsuario("Termination necesita al menos 2 BDs en la tabla.")
            bd_baja = bd_implicado
            elegibles = [b for b in bds_actuales if b != bd_baja]
        else:
            escenario = escenario or "Distribution with current HC"
            elegibles = bds_actuales

        avisar(f"⏳ 2/5 Leyendo mapa KML… (inició {hora()})")
        gdf_kml = leer_kml(descargar_kml(drive, kml_url))
        gdf, gdf_fuera = cruzar_kml(gdf_kml, df)
        if len(gdf) == 0:
            raise ErrorUsuario("Cruce fallido: los IDs/nombres del KML no coinciden con la tabla.")
        if len(gdf) < 0.5 * len(df):
            raise ErrorUsuario(f"Solo {len(gdf)} de {len(df)} áreas de la tabla están en el KML de H3. "
                               "Revisa que la ciudad (C5) y el link del KML correspondan.")
        vecinos = calcular_vecinos(gdf)
        centroides = dict(zip(gdf["BD Area ID"], gdf.to_crs(epsg=3857).geometry.centroid))

        areas = df["BD Area ID"].tolist()
        shops = dict(zip(df["BD Area ID"], df["Rs 1"].astype(float)))
        bd_original = dict(zip(df["BD Area ID"], df["BD Actual"]))
        nombre_de = {a: (n.strip() or a) for a, n in zip(df["BD Area ID"], df["BD Area"])} \
            if "BD Area" in df.columns else {a: a for a in areas}
        sin_poligono = [a for a in areas if a not in centroides]
        sin_vecinos = [a for a in areas if a in centroides and not vecinos.get(a)]
        avisos = []
        nbh = {}
        if cfg["modo"] == "nbh":
            col_nbh = next((c for c in COLUMNAS_NBH if c in df.columns), None)
            if col_nbh is None:
                raise ErrorUsuario("Para balancear por neighborhood la tabla de áreas necesita una "
                                   "columna con encabezado 'NBH'. Usa el botón normal si esta ciudad no tiene NBH.")
            nbh = {a: str(g).strip() for a, g in zip(df["BD Area ID"], df[col_nbh])
                   if str(g).strip() and not str(g).strip().startswith("#")}
            if not nbh:
                raise ErrorUsuario("La columna 'NBH' está vacía. Usa el botón normal si esta ciudad no tiene NBH.")
            if len(nbh) < len(areas):
                avisos.append(f"{len(areas) - len(nbh)} área(s) sin NBH (no entran en la regla de NBH)")

        avisar(f"⏳ 3/5 Calculando propuestas… (inició {hora()})")
        # Nodo raíz (New Hire / Termination): cada BD conserva su área con más shops
        raices = definir_raices(areas, shops, bd_original, elegibles, escenario, bd_nuevo=bd_nuevo)
        inicial, avisos_ini = preparar_asignacion_inicial(
            areas, shops, vecinos, bd_original, elegibles, centroides, raices, bd_nuevo=bd_nuevo)
        avisos += avisos_ini
        # Reasignar áreas del BD que sale o sin BD no cuenta como "movimiento"
        sin_costo = {a for a in areas if bd_original[a] not in set(elegibles) or bd_original[a] == ""}
        motor = Balanceador(areas, shops, vecinos, bd_original, elegibles,
                            fijas=set(sin_poligono) | set(raices.values()),
                            sin_costo=sin_costo, nbh=nbh)

        # Paso 1 (tolerancia primero): balance puro, sin NBH, para saber cuál es la
        # tolerancia más baja alcanzable. Este resultado no se publica.
        calibracion = motor.resolver(inicial, 1.0, 0.0, usar_nbh=False,
                                     tiempo_max=TIEMPO_POR_PROPUESTA, max_sin_mejora=MAX_ITER_SIN_MEJORA)
        d_cal = motor.resumen(calibracion)["desviacion_max"]
        tolerancia = next((x for x in TOLERANCIAS if d_cal <= x + 1e-9), None)
        resumen_txt = [f"tolerancia ±{tolerancia:.0%}" if tolerancia is not None else "sin tolerancia alcanzable"]
        print(f"Calibración: desv. máx {d_cal:.1%} -> tolerancia {tolerancia}")

        # Paso 2: las 3 propuestas, todas dentro de esa tolerancia y con la regla de NBH
        resultados, previas = {}, []
        for nombre, w1, w2 in PROPUESTAS:
            sol = motor.resolver(inicial, w1, w2, previas=previas, tolerancia=tolerancia,
                                 usar_nbh=bool(nbh),
                                 tiempo_max=TIEMPO_POR_PROPUESTA, max_sin_mejora=MAX_ITER_SIN_MEJORA)
            if sol is None:
                resultados[nombre] = None
                resumen_txt.append(f"P{nombre[-1]}: sin propuesta distinta")
                continue
            previas.append(sol)
            resultados[nombre] = sol
            r = motor.resumen(sol)
            print(f"{nombre}: desv. máx {r['desviacion_max']:.1%}, movimientos {r['movimientos']}, "
                  f"cargas {r['cargas']}")
            texto = f"P{nombre[-1]}: ±{r['desviacion_max']:.0%}, {r['movimientos']} mov"
            if r["bds_por_nbh"]:
                conteo = list(r["bds_por_nbh"].values())
                texto += f", NBH con 1 BD {sum(1 for n in conteo if n == 1)}/{len(conteo)}"
                if max(conteo) > 3:
                    texto += f" (máx {max(conteo)} BDs)"
            resumen_txt.append(texto)
            if tolerancia is not None and r["desviacion_max"] > tolerancia + 1e-9:
                avisos.append(f"{nombre} no logró quedar dentro de ±{tolerancia:.0%}")

        avisar(f"⏳ 4/5 Escribiendo resultados… (inició {hora()})")
        # --- Summary: columnas Propuesta 1..3 (se ubican por encabezado) ---
        col_p1 = encabezados.index("Propuesta 1") + 1
        fila_ini = fila_enc + 1
        letra_ini = re.sub(r"\d", "", rowcol_to_a1(1, col_p1))
        letra_fin = re.sub(r"\d", "", rowcol_to_a1(1, col_p1 + 2))
        hoja.batch_clear([f"{letra_ini}{fila_ini}:{letra_fin}"])
        fila_fin = int(df["_fila_hoja"].max())
        bloque = [["", "", ""] for _ in range(fila_ini, fila_fin + 1)]
        for _, row in df.iterrows():
            i = int(row["_fila_hoja"]) - fila_ini
            for k, (nombre, _, _) in enumerate(PROPUESTAS):
                sol = resultados[nombre]
                bloque[i][k] = sol[row["BD Area ID"]] if sol else "Sin Asignar"
        hoja.update(values=bloque, range_name=f"{rowcol_to_a1(fila_ini, col_p1)}:{rowcol_to_a1(fila_fin, col_p1 + 2)}")

        # --- Hoja portfolio: mismas columnas, por encabezado ---
        try:
            port = libro.worksheet("portfolio")
            raw = port.get_all_values()
            enc_p = [c.strip() for c in raw[0]]
            if "ID de BD Area" not in enc_p or "Propuesta 1" not in enc_p:
                raise ErrorUsuario("portfolio no tiene 'ID de BD Area' o 'Propuesta 1'")
            c_id, c_p1 = enc_p.index("ID de BD Area"), enc_p.index("Propuesta 1") + 1
            mapa_ids = {solo_digitos(a): a for a in areas}
            datos_port = []
            for fila in raw[1:]:
                a = mapa_ids.get(solo_digitos(fila[c_id]) if c_id < len(fila) else "")
                if a and solo_digitos(a):
                    datos_port.append([(resultados[n][a] if resultados[n] else "Sin Asignar")
                                       for n, _, _ in PROPUESTAS])
                else:
                    datos_port.append(["", "", ""])
            li = re.sub(r"\d", "", rowcol_to_a1(1, c_p1))
            lf = re.sub(r"\d", "", rowcol_to_a1(1, c_p1 + 2))
            port.batch_clear([f"{li}2:{lf}"])
            if datos_port:
                port.update(values=datos_port,
                            range_name=f"{rowcol_to_a1(2, c_p1)}:{rowcol_to_a1(1 + len(datos_port), c_p1 + 2)}")
        except Exception as e:
            print("Error actualizando portfolio:\n", traceback.format_exc())
            avisos.append(f"no se actualizó 'portfolio' ({e})")

        # --- Mapa ---
        avisar(f"⏳ 5/5 Generando mapa… (inició {hora()})")
        gdf_mapa = gdf[["BD Area ID", "Rs 1", "BD Actual", "geometry"]].copy()
        gdf_mapa["BD Area"] = gdf_mapa["BD Area ID"].map(nombre_de)
        gdf_mapa["NBH"] = gdf_mapa["BD Area ID"].map(nbh).fillna("")
        for nombre, _, _ in PROPUESTAS:
            sol = resultados[nombre]
            gdf_mapa[nombre] = gdf_mapa["BD Area ID"].map(sol) if sol else "Sin Asignar"
        colores = {bd: COLORES[i % len(COLORES)] for i, bd in enumerate(sorted(set(bds_actuales) | set(elegibles)))}
        colores["Sin Asignar"] = "#000000"
        mapa = generar_mapa(gdf_mapa, [n for n, _, _ in PROPUESTAS], colores, fuera=gdf_fuera)
        sufijo = " por NBH" if cfg["modo"] == "nbh" else ""
        nombre_archivo = f"Mapa Propuesta {ciudad}, {escenario}{sufijo}.html"
        ruta = f"/tmp/{uuid.uuid4().hex}.html"
        mapa.save(ruta)
        try:
            subido = drive.files().create(
                body={"name": nombre_archivo, "parents": [cfg["carpetaMapasId"]]},
                media_body=MediaFileUpload(ruta, mimetype="text/html", resumable=True),
                fields="id", supportsAllDrives=True,
            ).execute()
        except HttpError as e:
            if codigo_http(e) not in (403, 404):
                raise
            # La cuenta no puede escribir en la carpeta de mapas: se guarda en su "Mi unidad"
            print("Sin acceso a la carpeta de mapas:\n", traceback.format_exc())
            subido = drive.files().create(
                body={"name": nombre_archivo},
                media_body=MediaFileUpload(ruta, mimetype="text/html", resumable=True),
                fields="id", supportsAllDrives=True,
            ).execute()
            avisos.append("tu cuenta no puede editar la carpeta de mapas: el mapa se guardó en tu Mi unidad")
        os.remove(ruta)
        file_id = subido["id"]
        if cfg.get("dominio"):
            try:
                drive.permissions().create(
                    fileId=file_id, supportsAllDrives=True,
                    body={"type": "domain", "role": "reader", "domain": cfg["dominio"]},
                ).execute()
            except HttpError as e:
                print("Aviso al dar permisos de dominio:\n", traceback.format_exc())
                avisos.append(f"el mapa NO se pudo compartir con {cfg['dominio']} ({motivo_http(e)})")
        base = f"https://drive.google.com/a/{cfg['dominio']}" if cfg.get("dominio") else "https://drive.google.com"
        enlace = f"{base}/uc?export=download&id={file_id}"
        texto_link = f"🗺️ Descargar Mapa {ciudad}, {escenario}".replace('"', "'")
        hoja.update(values=[[f'=HYPERLINK("{enlace}", "{texto_link}")']], range_name="H7", raw=False)

        if sin_poligono:
            avisos.append(f"área(s) que no están en el KML (se quedaron con su BD): {', '.join(nombre_de[a] for a in sin_poligono[:5])}")
        if sin_vecinos:
            avisos.append(f"área(s) del KML que no tocan a ninguna otra: {', '.join(nombre_de[a] for a in sin_vecinos[:5])}")
        partidos = sorted({b for n, _, _ in PROPUESTAS if resultados[n]
                           for b in motor.resumen(resultados[n])["bds_discontinuos"]})
        if partidos:
            avisos.append(f"BD(s) con territorio en más de un pedazo (ya venía así o hay islas en el mapa): {', '.join(partidos)}")
        mensaje = f"✅ Listo {hora()} · " + " · ".join(resumen_txt)
        if avisos:
            mensaje += " · ⚠️ " + "; ".join(avisos)
        avisar(mensaje)
        _estado["estado"] = "listo"

    except ErrorUsuario as e:
        avisar(f"❌ {e}")
        _estado["estado"] = "error"
    except HttpError as e:
        print("ERROR FATAL:\n", traceback.format_exc())
        avisar(f"❌ Google rechazó una operación (código {codigo_http(e)}: {motivo_http(e)}). "
               "Revisa los logs de Render para más detalle.")
        _estado["estado"] = "error"
    except Exception as e:
        print("ERROR FATAL:\n", traceback.format_exc())
        avisar(f"❌ Error inesperado ({type(e).__name__}: {str(e)[:160]}). Revisa los logs de Render.")
        _estado["estado"] = "error"
    finally:
        _candado.release()


# ===========================================================================
# ENDPOINTS
# ===========================================================================
@app.route("/", methods=["GET"])
@app.route("/estado", methods=["GET"])
def estado():
    # Solo id y estado: el detalle (nombres de BDs, errores) se lee en la celda de estado de la hoja
    return jsonify({"id": _estado["id"], "estado": _estado["estado"]}), 200


@app.route("/optimizar", methods=["POST"])
def optimizar():
    auth = request.headers.get("Authorization", "")
    if not auth.startswith("Bearer "):
        return jsonify({"error": "Falta token de autorización"}), 401
    datos = request.get_json(silent=True) or {}
    if not datos.get("spreadsheetId") or not datos.get("carpetaMapasId"):
        return jsonify({"error": "Faltan datos en la petición. Actualiza el Apps Script a la versión nueva."}), 400
    cfg = {
        "spreadsheetId": str(datos["spreadsheetId"]),
        "carpetaMapasId": str(datos["carpetaMapasId"]),
        "dominio": str(datos.get("dominio") or ""),
        "celdaEstado": str(datos.get("celdaEstado") or "H8"),
        "zonaHoraria": str(datos.get("zonaHoraria") or "America/Mexico_City"),
        "modo": "nbh" if str(datos.get("modo") or "").lower() == "nbh" else "original",
    }
    try:
        ZoneInfo(cfg["zonaHoraria"])
    except Exception:
        cfg["zonaHoraria"] = "America/Mexico_City"

    if not _candado.acquire(blocking=False):
        return jsonify({"error": "Ya hay un balanceo en curso (puede ser de otra ciudad). "
                                 "Espera unos minutos y vuelve a intentar."}), 409
    job_id = uuid.uuid4().hex[:8]
    _estado.update({"id": job_id, "estado": "corriendo", "mensaje": "⏳ Iniciando…"})
    try:
        threading.Thread(target=ejecutar_trabajo, args=(job_id, auth[7:], cfg), daemon=True).start()
    except Exception:
        _candado.release()
        raise
    return jsonify({"id": job_id, "estado": "corriendo"}), 202


if __name__ == "__main__":
    port = int(os.environ.get("PORT", 10000))
    app.run(host="0.0.0.0", port=port, threaded=True)

