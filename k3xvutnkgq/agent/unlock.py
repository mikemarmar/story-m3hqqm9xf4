#!/usr/bin/env python3
"""Unlock the private family data on this computer. Needs only Python 3.8 or newer; nothing to install.

    python3 unlock.py               asks for the family password and writes the folder ./family-data
    python3 unlock.py --pictures    also gets the pictures of the records
    python3 unlock.py --out FOLDER  writes somewhere else

Without a keyboard (when an assistant runs it), put the password in the environment variable FAMILY_PASSWORD.
The password is used only on this computer. It is never sent, printed or saved. This script only downloads from BASE.
"""
import argparse, base64, getpass, gzip, hashlib, json, os, sys, urllib.request
BASE = "https://mikemarmar.github.io/story-m3hqqm9xf4/k3xvutnkgq/agent/"


def get(path):
    req = urllib.request.Request(BASE + path, headers={"User-Agent": "family-data-unlock"})
    with urllib.request.urlopen(req, timeout=120) as r:
        return r.read()


# ---- AES-256-GCM. The `cryptography` package is used when it is there; if not, the plain Python below does the same, slower. ----
def _tables():
    s, p, q = [0] * 256, 1, 1
    while True:
        p = p ^ ((p << 1) & 255) ^ (0x1B if p & 128 else 0)
        q ^= q << 1; q ^= q << 2; q ^= q << 4; q &= 255
        if q & 128: q ^= 9
        r = lambda n: ((q << n) | (q >> (8 - n))) & 255
        s[p] = q ^ r(1) ^ r(2) ^ r(3) ^ r(4) ^ 0x63
        if p == 1: break
    s[0] = 0x63
    x2 = lambda v: ((v << 1) ^ (0x1B if v & 128 else 0)) & 255
    t0 = [(x2(v) << 24) | (v << 16) | (v << 8) | (x2(v) ^ v) for v in s]
    rot = lambda t: [(w >> 8) | ((w & 255) << 24) for w in t]
    t1 = rot(t0); t2 = rot(t1); t3 = rot(t2)
    return s, t0, t1, t2, t3


def _plain_gcm(key, iv, data):
    S, T0, T1, T2, T3 = _tables()
    w = [int.from_bytes(key[i:i + 4], "big") for i in range(0, 32, 4)]; rc = 1
    sub = lambda v: (S[v >> 24] << 24) | (S[v >> 16 & 255] << 16) | (S[v >> 8 & 255] << 8) | S[v & 255]
    for i in range(8, 60):
        t = w[i - 1]
        if i % 8 == 0: t = sub(((t << 8) | (t >> 24)) & 0xFFFFFFFF) ^ (rc << 24); rc = (rc << 1) ^ (0x11B if rc & 128 else 0)
        elif i % 8 == 4: t = sub(t)
        w.append(w[i - 8] ^ t)
    mid = [tuple(w[i:i + 4]) for i in range(4, 56, 4)]

    def block(a, b, c, d):
        a ^= w[0]; b ^= w[1]; c ^= w[2]; d ^= w[3]
        for k0, k1, k2, k3 in mid:
            a, b, c, d = (T0[a >> 24] ^ T1[b >> 16 & 255] ^ T2[c >> 8 & 255] ^ T3[d & 255] ^ k0, T0[b >> 24] ^ T1[c >> 16 & 255] ^ T2[d >> 8 & 255] ^ T3[a & 255] ^ k1,
                          T0[c >> 24] ^ T1[d >> 16 & 255] ^ T2[a >> 8 & 255] ^ T3[b & 255] ^ k2, T0[d >> 24] ^ T1[a >> 16 & 255] ^ T2[b >> 8 & 255] ^ T3[c & 255] ^ k3)
        f = lambda p, q, r, s, k: ((S[p >> 24] << 24) | (S[q >> 16 & 255] << 16) | (S[r >> 8 & 255] << 8) | S[s & 255]) ^ k
        return (f(a, b, c, d, w[56]) << 96) | (f(b, c, d, a, w[57]) << 64) | (f(c, d, a, b, w[58]) << 32) | f(d, a, b, c, w[59])

    ct, tag = data[:-16], data[-16:]
    n = [int.from_bytes(iv[i:i + 4], "big") for i in (0, 4, 8)]
    # GHASH with one table of 256 entries for each of the 16 bytes
    R = 0xE1 << 120; h = block(0, 0, 0, 0); pw = []
    for _ in range(128): pw.append(h); h = (h >> 1) ^ (R if h & 1 else 0)
    M = []
    for j in range(16):
        row = [0] * 256
        for bit in range(8): row[128 >> bit] = pw[8 * j + bit]
        for v in range(1, 256):
            low = v & -v
            if v != low: row[v] = row[v ^ low] ^ row[low]
        M.append(row)
    M0, M1, M2, M3, M4, M5, M6, M7, M8, M9, Ma, Mb, Mc, Md, Me, Mf = M
    mul = lambda b: (M0[b[0]] ^ M1[b[1]] ^ M2[b[2]] ^ M3[b[3]] ^ M4[b[4]] ^ M5[b[5]] ^ M6[b[6]] ^ M7[b[7]] ^ M8[b[8]] ^ M9[b[9]] ^ Ma[b[10]] ^ Mb[b[11]] ^ Mc[b[12]] ^ Md[b[13]] ^ Me[b[14]] ^ Mf[b[15]])
    y = 0
    for i in range(0, len(ct), 16): y = mul((y ^ int.from_bytes(ct[i:i + 16].ljust(16, b"\0"), "big")).to_bytes(16, "big"))
    y = mul((y ^ (len(ct) * 8)).to_bytes(16, "big"))
    if (y ^ block(*n, 1)).to_bytes(16, "big") != tag: raise ValueError("wrong password")
    out = bytearray()
    for k, i in enumerate(range(0, len(ct), 16)):
        c = ct[i:i + 16]; out += (int.from_bytes(c.ljust(16, b"\0"), "big") ^ block(*n, k + 2)).to_bytes(16, "big")[:len(c)]
    return bytes(out)


def unlock(key, blob):
    """blob = 12 bytes of nonce, then the locked data with its 16-byte tag at the end"""
    try:
        from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    except ImportError:
        return _plain_gcm(key, blob[:12], blob[12:])
    from cryptography.exceptions import InvalidTag
    try: return AESGCM(key).decrypt(blob[:12], blob[12:], None)
    except InvalidTag: raise ValueError("wrong password")


def main():
    a = argparse.ArgumentParser(description="Unlock the private family data on this computer.")
    a.add_argument("--out", default="family-data"); a.add_argument("--pictures", action="store_true"); o = a.parse_args()
    pw = os.environ.get("FAMILY_PASSWORD", "")
    if not pw:
        if not sys.stdin.isatty(): sys.exit("A password is needed. Run this in a terminal and type it, or set FAMILY_PASSWORD.")
        pw = getpass.getpass("Family password (it does not show while you type): ")
    lock = json.loads(get("lock.json"))
    key = hashlib.pbkdf2_hmac("sha256", pw.strip().lower().encode(), base64.b64decode(lock["salt"]), lock["iterations"], 32)
    try: files = json.loads(gzip.decompress(unlock(key, get("family.bin"))))
    except ValueError: sys.exit("That password did not work. Each version of the site has its own password.")
    os.makedirs(o.out, exist_ok=True)
    for name, text in files["files"].items():
        with open(os.path.join(o.out, os.path.basename(name)), "w", encoding="utf-8") as f: f.write(text)
    if o.pictures:
        os.makedirs(os.path.join(o.out, "pictures"), exist_ok=True)
        for i, (name, h) in enumerate(files["pictures"].items(), 1):
            print("picture", i, "of", len(files["pictures"]), flush=True)
            with open(os.path.join(o.out, "pictures", os.path.basename(name) + ".jpg"), "wb") as f: f.write(unlock(key, get("../r/" + h + ".bin")))
    print("Done. Start with", os.path.join(o.out, "GUIDE.md"))
    print("These files are not locked. Keep them private.")


if __name__ == "__main__":
    main()
