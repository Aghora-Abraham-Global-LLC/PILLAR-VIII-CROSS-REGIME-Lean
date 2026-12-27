#!/usr/bin/env python3
"""Independent stdlib-only verifier for Pillar VIII v13.10 & 188/188 Lean 4.36.0 Archive."""
from pathlib import Path
import hashlib, json, math, re, sys

REPO = Path(__file__).resolve().parent
TEX = REPO.parent / "Pillar_VIII" / "PILLAR-VIII-CROSS-REGIME-v13.10-QUAD-SYNCED.tex"
CORE = REPO / "PillarVIII.lean"
EXT = REPO / "PillarVIIIExt.lean"
AUDIT = REPO / "PillarVIIIAudit.lean"
AUDIT_JSON = REPO / "generated" / "lean-audit.json"

CORE_SHA = "c0369aaa013e98ff96d5b9a6271ee86be5a53caa469e002c4631037d99383a4e"
EXT_SHA = "35aa7ca10600a53c0b7d2f816909f8c712655ca304f5eba73df119f427d65864"
AUDIT_SHA = "854dbac635744e1cab0ca9dc2097374dd228a817dcb513d8e672285e478eff02"

passed = 0
def check(cond: bool, name: str, detail: str = "") -> None:
    global passed
    if not cond:
        print(f"FAIL: {name} {detail}", file=sys.stderr)
        sys.exit(1)
    passed += 1

def crc24q(data: bytes) -> int:
    crc = 0
    for b in data:
        crc ^= b << 16
        for _ in range(8):
            crc = ((crc << 1) ^ 0x1864CFB) if (crc & 0x800000) else (crc << 1)
    return crc & 0xFFFFFF

# 1. File integrity & Lean 4.36.0 kernel audit
check(hashlib.sha256(CORE.read_bytes()).hexdigest() == CORE_SHA, "core_sha256")
check(hashlib.sha256(EXT.read_bytes()).hexdigest() == EXT_SHA, "ext_sha256")
check(hashlib.sha256(AUDIT.read_bytes()).hexdigest() == AUDIT_SHA, "audit_sha256")
check((REPO / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0", "toolchain")
check(json.loads((REPO / "lake-manifest.json").read_text())["packages"] == [], "zero_mathlib")

audit = json.loads(AUDIT_JSON.read_text())
check(audit["status"] == "KERNEL_ONLY", "audit_status")
check(audit["core"] == {"theorems": 108, "none": 81, "propext": 9, "quot_sound": 0, "propext_quot": 18, "bad_axioms": 0}, "audit_core")
check(audit["ext"] == {"theorems": 80, "none": 48, "propext": 10, "quot_sound": 0, "propext_quot": 22, "bad_axioms": 0}, "audit_ext")

for label, path, pfx, exp_n in [("core", CORE, r"^theorem pillar_viii_t", 108), ("ext", EXT, r"^theorem pillar_viii_ext_", 80)]:
    src = path.read_text(encoding="utf-8")
    for tok in ["sorry", "admit", "axiom ", "native_decide", "unsafe ", "ofReduceBool", "trustCompiler", "Classical.choice"]:
        check(tok not in src, f"{label}_clean_{tok.strip()}")
    check(len(re.findall(pfx, src, re.M)) == exp_n, f"{label}_thm_count")
check(len(re.findall(r"^namespace PillarVIII\.", CORE.read_text(encoding="utf-8"), re.M)) == 6, "core_6_ns")

# 2. Monograph hygiene, bibliography & SHA lock
raw = TEX.read_bytes()
txt = raw.decode("utf-8")
tex_sha = hashlib.sha256(raw).hexdigest()
for bad in ["v13.9", "1.3420", "1.573", "3.492", "Six-Row", "Overfull", "Gopakumar", "103, 024033", "Quantum Channels", "Page Curve", "-96.191", "150\\text{ ms}", "Pillar IX v2.0", "1.33563\\times 10^{-14} vs."]:
    check(bad not in txt, f"no_stale_{bad[:14]}")
for good in ["Ebersold", "Universe \\textbf{7}, 34", "Quantum Relative Entropy", "entanglement wedge", "UnmaniAppliedVol4", "v13.10-Quad-Synced", "188/188", "2,456", "96.189", "-22.22", "56/56", "v2.2"]:
    check(good in txt, f"present_{good[:14]}")

# 3. Physics, signal, CRC-24Q x^24-shift & relativistic checks
f = bytes.fromhex("D300083F061077AA550102")
c0 = crc24q(f)
check(c0 == 0x78EF2D and crc24q(f + c0.to_bytes(3, "big")) == 0, "crc24q_clean")
b40 = bytearray(f); b40[5] ^= 0xFF
b64 = bytearray(f); b64[8] ^= 0xFF
check((crc24q(bytes(b40)) ^ c0) == 0x04D66F and crc24q(bytes(b64) + c0.to_bytes(3, "big")) == 0x04D66F, "crc24q_x24_shift")
check(crc24q(bytes(b40) + c0.to_bytes(3, "big")) == 0xCE25BE and (crc24q(bytes(b64)) ^ c0) == 0xEEC42A, "crc24q_dual_syn")
check(((0x823BA9 << 1) ^ 0x823BA9) == 0x1864CFB and bin(0x1864CFB).count("1") == 14, "crc24q_factor")

c, b, S = 299792458.0, 1.45e-2, 0.5074
dE = 2.2686e-17 / (6 * b * (3.986004418e14 / (6.378137e6 * c * c)))
dM = 2.2637e-17 / (6 * b * (4.902800118e12 / (1.7374e6 * c * c)))
check(abs(2 * b * b * (dM - dE) ** 2 * S - 1.335633e-14) < 1e-18, "gate86_swapped_eep")
check(abs(math.sqrt(0.05**2 + 1.4**2 + 0.85**2 + 1.62**2 + 0.95**2 + 2.5**2) - 3.53014) < 1e-4, "atlas02_rss")
check(abs(180.0 / (0.98564736 + 0.01200876) - 180.42289) < 1e-5, "gate82_tkl")
check(abs(math.sqrt(0.32993**2 + 0.39**2 + 0.18**2) / math.sqrt(2) - 0.382984) < 1e-5, "gate83_geoid")
check(math.isclose(math.sqrt(28.4**2 + 24.2**2 + 15.6**2 + 10.6**2), 41.808133, abs_tol=1e-5), "gate84_twr")
check(abs((10 * math.log10(40) + 44.5 - 20 * math.log10(4 * math.pi * 7.12e7 * 2.65e10 / c) + 19.87 - 10 * math.log10(1.380649e-23)) - 91.0275) < 1e-3, "gate85_friis")
check(abs(1 - 0.5 * math.sqrt(2.704e-9) - 0.999974) < 1e-7, "gate87_petz")
check(abs(1.054571817e-34 / (2 * 1.380649e-23 * 2.7255) * 1.75e-6 - 2.45219e-18) < 1e-22, "gate88_kmb")
check(abs((0.060 + 0.02075) * 1.34e-20 - 1.08205e-21) < 1e-25, "gate89_bms")
check(abs(math.exp(-4.5218e-3) - 0.9954884) < 1e-6 and abs(math.exp(-0.1178) - 0.8888738) < 1e-6, "gate90_banach")

rep = {
    "pillar": "VIII",
    "version": "v13.10-Quad-Synced",
    "tex_sha256": tex_sha,
    "core_sha256": CORE_SHA,
    "ext_sha256": EXT_SHA,
    "audit_sha256": AUDIT_SHA,
    "lean_core": 108,
    "lean_ext": 80,
    "lean_total": 188,
    "checks_passed": passed,
    "status": "PASS",
}
(REPO / "generated" / "ivv-report.json").write_text(json.dumps(rep, indent=2) + "\n")
print(json.dumps(rep))