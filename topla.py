#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Basın Radarı — dış toplayıcı.

Tarama sitede değil burada yapılır. Ücretsiz haber dizinlerinde (Google Haberler,
Bing Haberler, GDELT) kelime bazlı arama yapar, bulduğu haberlerin yalnızca
başlık + adres + kaynak + tarih bilgisini tek seferde siteye yollar. Site hiçbir
dış siteye istek atmaz; aldığı listeyi eklentinin kendi kayıt koduyla yazar.

Sunucu koruma kuralları:
  - DUR dosyası varsa çalışmaz.
  - Aynı anda tek koşu (kilit). Son koşudan 35 dk geçmeden yeniden başlamaz
    (Mac uykudan kalkınca kaçan koşular üst üste binmesin).
  - Önce sitenin sağlığına bakar; site yavaşsa hiçbir şey yollamaz.
  - Koşu başına en fazla AZAMI_GONDERIM haber, 150'lik partiler, arada bekleme.
  - Site hata verirse durur; gönderilemeyenler sonraki koşuda yeniden denenir.

Kullanım:  python3 topla.py [--zorla] [--kuru] [--hepsi]
  --zorla  35 dk kuralını atla      --kuru  siteye yollama, yalnız say
  --hepsi  dönüşümlü sorguların tamamını bu koşuda çalıştır (ilk doldurma)
"""
import base64
import calendar
import fcntl
import hashlib
import html
import json
import os
import re
import sqlite3
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from email.utils import parsedate_to_datetime
from pathlib import Path

KOK = Path(__file__).resolve().parent
UA = ("Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/140.0 Safari/537.36")

ASGARI_ARA = 35 * 60        # iki koşu arası en az süre (sn)
SAGLIK_SINIRI = 12.0        # durum ucu bundan yavaşsa site yorgun sayılır (sn)
DONUSUMLU_ADET = 30         # koşu başına dönüşümlü sorgu
COZME_BUTCESI = 350         # koşu başına çözülecek Google bağlantısı
AZAMI_GONDERIM = 1200       # koşu başına siteye yollanacak haber
PARTI = 150
EN_ESKI = 3 * 86400         # bundan eski haber alınmaz
GECIKME_SINIRI = 12 * 3600  # çözülemeyen bağlantı bu kadar bekledikten sonra Google adresiyle yollanır

BASLANGIC = time.time()
ZORLA = "--zorla" in sys.argv
KURU = "--kuru" in sys.argv
HEPSI = "--hepsi" in sys.argv

SURUMLER = {  # Google Haberler sürümleri: kod -> (hl, gl, ceid, dil)
    "TR": ("tr", "TR", "TR:tr", "tr"), "US": ("en-US", "US", "US:en", "en"),
    "GB": ("en-GB", "GB", "GB:en", "en"), "DE": ("de", "DE", "DE:de", "de"),
    "FR": ("fr", "FR", "FR:fr", "fr"), "ES": ("es", "ES", "ES:es", "es"),
    "IT": ("it", "IT", "IT:it", "it"), "RU": ("ru", "RU", "RU:ru", "ru"),
    "SA": ("ar", "SA", "SA:ar", "ar"), "EG": ("ar", "EG", "EG:ar", "ar"),
    "BR": ("pt-BR", "BR", "BR:pt-419", "pt"), "IN": ("en-IN", "IN", "IN:en", "en"),
    "PK": ("en-PK", "PK", "PK:en", "en"), "GR": ("el", "GR", "GR:el", "el"),
    "PL": ("pl", "PL", "PL:pl", "pl"), "UA": ("uk", "UA", "UA:uk", "uk"),
    "ID": ("id", "ID", "ID:id", "id"), "JP": ("ja", "JP", "JP:ja", "ja"),
    "KR": ("ko", "KR", "KR:ko", "ko"), "NL": ("nl", "NL", "NL:nl", "nl"),
}
BING_PAZAR = {"TR": "tr-TR", "US": "en-US", "GB": "en-GB", "DE": "de-DE", "FR": "fr-FR",
              "ES": "es-ES", "IT": "it-IT", "RU": "ru-RU", "SA": "ar-SA", "BR": "pt-BR"}
GENEL_TLD = {"co", "io", "tv", "me", "ai", "cc", "to", "fm", "ws", "gg", "ly", "eu", "app", "dev"}
ATLANAN_ALAN = {"msn.com", "news.google.com", "google.com", "bing.com", "youtube.com", "facebook.com",
                "x.com", "twitter.com", "instagram.com", "envantermedya.com"}
GDELT_DIL = {"turkish": "tr", "english": "en", "arabic": "ar", "german": "de", "french": "fr",
             "russian": "ru", "spanish": "es", "italian": "it", "portuguese": "pt", "polish": "pl",
             "ukrainian": "uk", "persian": "fa", "greek": "el", "japanese": "ja", "korean": "ko",
             "chinese": "zh", "dutch": "nl", "indonesian": "id", "hebrew": "he", "azerbaijani": "az",
             "urdu": "ur", "hindi": "hi", "romanian": "ro", "bulgarian": "bg", "serbian": "sr",
             "croatian": "hr", "czech": "cs", "hungarian": "hu", "swedish": "sv", "norwegian": "no",
             "danish": "da", "finnish": "fi", "malay": "ms", "vietnamese": "vi", "thai": "th",
             "bengali": "bn", "albanian": "sq", "georgian": "ka", "armenian": "hy", "kazakh": "kk"}
GDELT_ULKE = {"turkey": "TR", "united states": "US", "united kingdom": "GB", "germany": "DE",
              "france": "FR", "russia": "RU", "china": "CN", "saudi arabia": "SA",
              "united arab emirates": "AE", "qatar": "QA", "israel": "IL", "iran": "IR", "italy": "IT",
              "spain": "ES", "poland": "PL", "ukraine": "UA", "india": "IN", "pakistan": "PK",
              "japan": "JP", "south korea": "KR", "brazil": "BR", "canada": "CA", "australia": "AU",
              "greece": "GR", "cyprus": "CY", "azerbaijan": "AZ", "egypt": "EG", "iraq": "IQ",
              "syria": "SY", "lebanon": "LB", "jordan": "JO", "kuwait": "KW", "libya": "LY",
              "algeria": "DZ", "morocco": "MA", "tunisia": "TN", "nigeria": "NG", "south africa": "ZA",
              "indonesia": "ID", "malaysia": "MY", "netherlands": "NL", "belgium": "BE",
              "sweden": "SE", "norway": "NO", "finland": "FI", "denmark": "DK", "switzerland": "CH",
              "austria": "AT", "romania": "RO", "bulgaria": "BG", "serbia": "RS", "croatia": "HR",
              "hungary": "HU", "czech republic": "CZ", "portugal": "PT", "kazakhstan": "KZ",
              "georgia": "GE", "armenia": "AM", "bangladesh": "BD", "somalia": "SO", "ethiopia": "ET",
              "kenya": "KE", "mexico": "MX", "argentina": "AR", "colombia": "CO", "chile": "CL",
              "philippines": "PH", "vietnam": "VN", "thailand": "TH", "singapore": "SG",
              "taiwan": "TW", "albania": "AL", "kosovo": "XK", "bosnia-herzegovina": "BA",
              "north macedonia": "MK", "ireland": "IE", "new zealand": "NZ", "oman": "OM",
              "bahrain": "BH", "sudan": "SD", "afghanistan": "AF", "uzbekistan": "UZ"}


def gunluk(*a):
    satir = time.strftime("%Y-%m-%d %H:%M:%S ") + " ".join(str(x) for x in a)
    print(satir, flush=True)
    with open(KOK / "kosu.log", "a", encoding="utf-8") as f:
        f.write(satir + "\n")


def indir(url, veri=None, basliklar=None, sure=25):
    h = {"User-Agent": UA, "Accept-Language": "tr,en;q=0.8"}
    if basliklar:
        h.update(basliklar)
    r = urllib.request.Request(url, data=veri, headers=h)
    with urllib.request.urlopen(r, timeout=sure) as y:
        return y.read()


def alan_adi(url):
    try:
        h = (urllib.parse.urlsplit(url).hostname or "").lower()
    except ValueError:
        return ""
    return h[4:] if h.startswith("www.") else h


def ulke_tahmin(alan, varsayilan):
    son = alan.rsplit(".", 1)[-1]
    if len(son) == 2 and son not in GENEL_TLD:
        return "GB" if son == "uk" else son.upper()
    return varsayilan


LISTE_SAYFASI = re.compile(r"/(haberleri|etiket|etiketler|tag|tags|konu|topic|topics|kategori|category|arama|search|author|yazar)(/|$)", re.I)


def liste_sayfasi(o):
    """Haber değil, etiket / konu / arama sayfası mı?"""
    yol = urllib.parse.urlsplit(o["adres"]).path
    if yol in ("", "/") or LISTE_SAYFASI.search(yol):
        return True
    return bool(re.search(r"\b(haberleri|son dakika haberleri)$", o["baslik"].strip(), re.I))


def duz(s, n):
    s = html.unescape(re.sub(r"<[^>]+>", " ", s or ""))
    return re.sub(r"\s+", " ", s).strip()[:n]


# ------------------------------------------------------------------ durum (sqlite)
vt = sqlite3.connect(KOK / "durum.sqlite")
vt.executescript("""
CREATE TABLE IF NOT EXISTS gor (kimlik TEXT PRIMARY KEY, ilk INTEGER, bitti INTEGER DEFAULT 0, veri TEXT);
CREATE TABLE IF NOT EXISTS ayar (ad TEXT PRIMARY KEY, deger TEXT);
""")


def ayar(ad, varsayilan=None):
    r = vt.execute("SELECT deger FROM ayar WHERE ad=?", (ad,)).fetchone()
    return r[0] if r else varsayilan


def ayar_yaz(ad, deger):
    vt.execute("INSERT OR REPLACE INTO ayar VALUES (?,?)", (ad, str(deger)))
    vt.commit()


# ------------------------------------------------------------------ sorgular
def ifade(t):
    t = t.strip()
    if t.startswith('"') or " " not in t:
        return t
    return "(" + t + ")"


def sorgulari_kur(durum, ek):
    """Dönüş: (sicak, donusumlu). Her sorgu: dict(q, surum, suz, bing)."""
    sicak, don = [], []
    for kimlik, p in durum["profiller"].items():
        suz = 1 if kimlik in ek.get("suzgecli_profiller", []) else 0
        ana = [ifade(x) for x in p["kurum"] + p["kisi"]]
        for i in range(0, len(ana), 8):
            q = " OR ".join(ana[i:i + 8])
            sicak.append({"q": q, "surum": "TR", "suz": suz, "bing": i == 0})
            don.append({"q": q, "surum": "US", "suz": suz, "bing": i == 0})
            don.append({"q": q, "surum": "GB", "suz": suz})
        urun = [ifade(x) for x in p["urun"]]
        for i in range(0, len(urun), 8):
            don.append({"q": " OR ".join(urun[i:i + 8]), "surum": "TR", "suz": suz})
    kel = [ifade(k if " " not in k or k.startswith('"') else '"' + k + '"') for k in durum.get("kelimeler", [])]
    for i in range(0, len(kel), 8):
        sicak.append({"q": " OR ".join(kel[i:i + 8]), "surum": "TR", "suz": 0})
    for s in ek.get("sicak", []):
        sicak.append({"q": s["q"], "surum": s.get("surum", "TR"), "suz": s.get("suz", 0), "bing": s.get("bing", False)})
    for s in ek.get("donusumlu", []):
        don.append({"q": s["q"], "surum": s.get("surum", "TR"), "suz": s.get("suz", 0)})
    return sicak, don


# ------------------------------------------------------------------ Google Haberler
def google_ara(s):
    hl, gl, ceid, dil = SURUMLER[s["surum"]]
    url = ("https://news.google.com/rss/search?q=" + urllib.parse.quote(s["q"] + " when:2d")
           + "&hl=%s&gl=%s&ceid=%s" % (hl, gl, urllib.parse.quote(ceid)))
    kok = ET.fromstring(indir(url))
    cikti = []
    for it in kok.iter("item"):
        bag = (it.findtext("link") or "").strip()
        m = re.search(r"/articles/([^?/]+)", bag)
        kay = it.find("source")
        if not m or kay is None:
            continue
        kad = (kay.text or "").strip()
        baslik = (it.findtext("title") or "").strip()
        if kad and baslik.endswith(" - " + kad):
            baslik = baslik[: -len(" - " + kad)]
        try:
            tarih = int(parsedate_to_datetime(it.findtext("pubDate")).timestamp())
        except Exception:
            tarih = int(time.time())
        alan = alan_adi(kay.get("url") or "")
        if not alan or not baslik:
            continue
        cikti.append({"gid": m.group(1), "adres": bag, "baslik": baslik, "ozet": "", "tarih": tarih,
                      "alan": alan, "ad": kad or alan, "dil": dil, "ulke": ulke_tahmin(alan, gl),
                      "suz": s["suz"]})
    return cikti


def google_coz(gid):
    """Google Haberler yönlendirme kimliğini gerçek haber adresine çevirir."""
    sayfa = indir("https://news.google.com/rss/articles/" + gid, sure=20).decode("utf-8", "ignore")
    sg = re.search(r'data-n-a-sg="([^"]+)"', sayfa)
    ts = re.search(r'data-n-a-ts="([^"]+)"', sayfa)
    if not sg or not ts:
        return None
    ic = ["garturlreq", [["X", "X", ["X", "X"], None, None, 1, 1, "US:en", None, 1, None, None, None,
                         None, None, 0, 1], "X", "X", 1, [1, 1, 1], 1, 1, None, 0, 0, None, 0],
          gid, int(ts.group(1)), sg.group(1)]
    veri = urllib.parse.urlencode({"f.req": json.dumps([[["Fbv4je", json.dumps(ic), None, "generic"]]])}).encode()
    y = indir("https://news.google.com/_/DotsSplashUi/data/batchexecute", veri,
              {"Content-Type": "application/x-www-form-urlencoded;charset=UTF-8"}, 20).decode("utf-8", "ignore")
    m = re.search(r'\[\\"garturlres\\",\\"(.*?)\\"', y)
    if not m:
        return None
    adres = m.group(1).encode("utf-8").decode("unicode_escape", "ignore") if "\\u" in m.group(1) else m.group(1)
    return adres if adres.startswith("http") else None


# ------------------------------------------------------------------ Bing Haberler
def bing_ara(s):
    pazar = BING_PAZAR.get(s["surum"])
    if not pazar:
        return []
    url = ("https://www.bing.com/news/search?q=" + urllib.parse.quote(s["q"])
           + "&format=rss&setmkt=" + pazar + "&qft=" + urllib.parse.quote('interval="7"'))
    govde = indir(url).decode("utf-8", "ignore")
    dil = SURUMLER[s["surum"]][3]
    cikti = []
    for it in re.findall(r"<item>(.*?)</item>", govde, re.S):
        def al(etiket):
            m = re.search(r"<%s>(.*?)</%s>" % (etiket, etiket), it, re.S)
            return html.unescape(m.group(1)).strip() if m else ""
        bag = al("link")
        m = re.search(r"[?&]url=([^&]+)", bag)
        adres = urllib.parse.unquote(m.group(1)) if m else bag
        alan = alan_adi(adres)
        if not alan or alan in ATLANAN_ALAN:
            continue
        try:
            tarih = int(parsedate_to_datetime(al("pubDate")).timestamp())
        except Exception:
            tarih = int(time.time())
        cikti.append({"adres": adres, "baslik": duz(al("title"), 480), "ozet": duz(al("description"), 300),
                      "tarih": tarih, "alan": alan, "ad": al("News:Source") or alan, "dil": dil,
                      "ulke": ulke_tahmin(alan, s["surum"]), "suz": s["suz"]})
    return cikti


# ------------------------------------------------------------------ GDELT
def gdelt_ara(q):
    url = ("https://api.gdeltproject.org/api/v2/doc/doc?query=" + urllib.parse.quote(q)
           + "&mode=artlist&format=json&maxrecords=250&timespan=1d&sort=datedesc")
    ham = indir(url, sure=40).decode("utf-8", "ignore")
    if not ham.lstrip().startswith("{"):
        raise RuntimeError(ham[:80])
    cikti = []
    for a in json.loads(ham, strict=False).get("articles", []):
        adres = a.get("url") or ""
        alan = alan_adi(adres)
        if not alan or alan in ATLANAN_ALAN or not a.get("title"):
            continue
        try:
            tarih = calendar.timegm(time.strptime(a["seendate"], "%Y%m%dT%H%M%SZ"))
        except Exception:
            tarih = int(time.time())
        dil = GDELT_DIL.get((a.get("language") or "").lower(), "")
        ulke = GDELT_ULKE.get((a.get("sourcecountry") or "").lower()) or ulke_tahmin(alan, "")
        cikti.append({"adres": adres, "baslik": duz(a["title"], 480), "ozet": "", "tarih": tarih,
                      "alan": alan, "ad": alan, "dil": dil, "ulke": ulke, "suz": 0})
    return cikti


# ------------------------------------------------------------------ site
class Site:
    def __init__(self):
        if os.environ.get("EMR_PAROLA"):
            g = {"site": os.environ.get("EMR_SITE", "https://envantermedya.com"),
                 "kullanici": os.environ["EMR_KULLANICI"], "parola": os.environ["EMR_PAROLA"]}
        else:
            g = json.loads((KOK / "gizli.json").read_text())
        self.kok = g["site"].rstrip("/")
        self.yetki = "Basic " + base64.b64encode((g["kullanici"] + ":" + g["parola"]).encode()).decode()

    def durum(self, alanlar):
        t = time.time()
        ham = indir(self.kok + "/wp-json/em-radar/v1/durum?_cb=%d%s" % (t, "&alanlar=1" if alanlar else ""),
                    basliklar={"Authorization": self.yetki}, sure=30)
        return json.loads(ham), time.time() - t

    def yolla(self, ogeler):
        veri = json.dumps({"ogeler": ogeler}).encode()
        ham = indir(self.kok + "/wp-json/em-radar/v1/al", veri,
                    {"Authorization": self.yetki, "Content-Type": "application/json"}, 90)
        return json.loads(ham)


def main():
    if (KOK / "DUR").exists():
        print("DUR dosyası var; çalışmıyor.")
        return 0
    kilit = open(KOK / "kilit", "w")
    try:
        fcntl.flock(kilit, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        print("başka bir koşu sürüyor; atlandı.")
        return 0
    simdi = int(time.time())
    if not ZORLA and simdi - int(ayar("son_kosu", 0)) < ASGARI_ARA:
        print("son koşudan 35 dk geçmedi; atlandı.")
        return 0
    ayar_yaz("son_kosu", simdi)

    # ---- 1) site sağlığı + sorgu listesi
    site = Site()
    alan_tazele = simdi - int(ayar("alan_zamani", 0)) > 86400 or not (KOK / "alanlar.json").exists()
    try:
        durum, sure = site.durum(alan_tazele)
    except Exception as e:
        gunluk("DURDU: site durum ucu yanıt vermedi:", repr(e)[:120])
        return 1
    if sure > SAGLIK_SINIRI:
        gunluk("DURDU: site yavaş (%.1f sn); bu koşu atlandı." % sure)
        return 1
    if "alanlar" in durum:
        (KOK / "alanlar.json").write_text(json.dumps(durum["alanlar"]))
        ayar_yaz("alan_zamani", simdi)
    dogrudan = set(json.loads((KOK / "alanlar.json").read_text()))
    ek = json.loads((KOK / "sorgular.json").read_text(encoding="utf-8"))
    sicak, don = sorgulari_kur(durum, ek)
    if HEPSI:
        secilen = don
    else:
        bas = int(ayar("donus", 0)) % max(1, len(don))
        secilen = (don + don)[bas:bas + DONUSUMLU_ADET]
        ayar_yaz("donus", (bas + DONUSUMLU_ADET) % max(1, len(don)))

    # ---- 2) Google Haberler
    sayac = {"google": 0, "bing": 0, "gdelt": 0, "g_hata": 0}
    aday = {}       # gid -> öğe (henüz çözülmemiş)
    hazir = {}      # kimlik -> öğe (gerçek adresli, yollanmaya hazır)

    def goruldu(kimlik):
        return vt.execute("SELECT bitti FROM gor WHERE kimlik=?", (kimlik,)).fetchone()

    for s in sicak + secilen:
        if sayac["g_hata"] >= 4:
            gunluk("Google Haberler üst üste hata verdi; bu koşuda bırakıldı.")
            break
        try:
            sonuc = google_ara(s)
            sayac["g_hata"] = 0
        except Exception as e:
            sayac["g_hata"] += 1
            time.sleep(8)
            continue
        for o in sonuc:
            if simdi - o["tarih"] > EN_ESKI or o["alan"] in ATLANAN_ALAN:
                continue
            r = goruldu("g:" + o["gid"])
            if r and r[0]:
                continue
            if not r:
                vt.execute("INSERT OR IGNORE INTO gor (kimlik, ilk) VALUES (?,?)", ("g:" + o["gid"], simdi))
            aday.setdefault(o["gid"], o)
            sayac["google"] += 1
        vt.commit()
        time.sleep(1.3)

    # ---- 3) Bing Haberler (yalnız işaretli sıcak sorgular; gerçek adres verir)
    for s in [x for x in sicak + secilen if x.get("bing")]:
        try:
            sonuc = bing_ara(s)
        except Exception:
            time.sleep(3)
            continue
        for o in sonuc:
            kim = "u:" + hashlib.sha1(o["adres"].encode()).hexdigest()
            if simdi - o["tarih"] > EN_ESKI or goruldu(kim):
                continue
            hazir[kim] = o
            sayac["bing"] += 1
        time.sleep(1.0)

    # ---- 4) GDELT (5 sn'de bir istek kuralı var)
    for q in ek.get("gdelt", []):
        try:
            sonuc = gdelt_ara(q)
        except Exception as e:
            gunluk("GDELT atlandı:", repr(e)[:90])
            time.sleep(7)
            continue
        for o in sonuc:
            kim = "u:" + hashlib.sha1(o["adres"].encode()).hexdigest()
            if simdi - o["tarih"] > EN_ESKI or goruldu(kim) or kim in hazir:
                continue
            hazir[kim] = o
            sayac["gdelt"] += 1
        time.sleep(6.5)

    # ---- 5) Google bağlantılarını gerçek adrese çöz (önce listede olmayan siteler, yeniler)
    sira = sorted(aday.values(), key=lambda o: (o["alan"] in dogrudan, -o["tarih"]))
    cozulen = ust_uste = 0
    for o in sira:
        kim = "g:" + o["gid"]
        ilk = vt.execute("SELECT ilk FROM gor WHERE kimlik=?", (kim,)).fetchone()[0]
        adres = vt.execute("SELECT veri FROM gor WHERE kimlik=?", (kim,)).fetchone()[0]
        if not adres and cozulen < COZME_BUTCESI and ust_uste < 6:
            try:
                adres = google_coz(o["gid"])
                ust_uste = 0 if adres else ust_uste + 1
            except Exception:
                ust_uste += 1
            cozulen += 1
            time.sleep(0.45)
        if adres:
            vt.execute("UPDATE gor SET veri=? WHERE kimlik=?", (adres, kim))
            alan = alan_adi(adres)
            if alan and alan not in ATLANAN_ALAN:
                o["adres"] = adres
                if alan != o["alan"]:
                    o["alan"] = alan
                hazir[kim] = o
            else:
                vt.execute("UPDATE gor SET bitti=1 WHERE kimlik=?", (kim,))
        elif simdi - ilk > GECIKME_SINIRI:
            if o["alan"] in dogrudan:
                vt.execute("UPDATE gor SET bitti=1 WHERE kimlik=?", (kim,))   # RSS zaten kapsıyor
            else:
                hazir[kim] = o                                               # Google adresiyle
    vt.commit()

    # ---- 6) siteye yolla
    for kim in [k for k, o in hazir.items() if liste_sayfasi(o)]:
        vt.execute("INSERT OR REPLACE INTO gor (kimlik, ilk, bitti) VALUES (?,?,1)", (kim, simdi))
        del hazir[kim]
    vt.commit()
    liste = sorted(hazir.items(), key=lambda kv: -kv[1]["tarih"])[:AZAMI_GONDERIM]
    yeni = yeni_kaynak = giden = 0
    if KURU:
        gunluk("KURU:", sayac, "hazır", len(liste), "çözülen", cozulen)
        alanlar = {o["alan"] for _, o in liste}
        print(len(alanlar), "alan;", len(alanlar - dogrudan), "tanesi listede yok")
        return 0
    for i in range(0, len(liste), PARTI):
        parca = liste[i:i + PARTI]
        govde = [{k: o[k] for k in ("adres", "baslik", "ozet", "tarih", "alan", "ad", "dil", "ulke", "suz")}
                 for _, o in parca]
        try:
            t = time.time()
            y = site.yolla(govde)
        except Exception as e:
            gunluk("DURDU: site kaydı kabul etmedi:", repr(e)[:160])
            break
        yeni += y.get("yeni", 0)
        yeni_kaynak += y.get("yeni_kaynak", 0)
        giden += len(parca)
        for kim, _ in parca:
            vt.execute("INSERT OR REPLACE INTO gor (kimlik, ilk, bitti) VALUES (?,?,1)", (kim, simdi))
        vt.commit()
        if time.time() - t > 30:
            gunluk("site yavaşladı (%.0f sn); kalanlar sonraki koşuya bırakıldı." % (time.time() - t))
            break
        time.sleep(3)

    vt.execute("DELETE FROM gor WHERE ilk < ?", (simdi - 30 * 86400,))
    vt.commit()
    gunluk("bitti: %d sorgu | google %d, bing %d, gdelt %d aday | çözülen %d | yollanan %d | yeni haber %d | yeni kaynak %d | %.0f sn"
           % (len(sicak) + len(secilen), sayac["google"], sayac["bing"], sayac["gdelt"], cozulen, giden,
              yeni, yeni_kaynak, time.time() - BASLANGIC))
    return 0


if __name__ == "__main__":
    sys.exit(main())
