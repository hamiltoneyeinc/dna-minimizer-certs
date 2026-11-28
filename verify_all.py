#!/usr/bin/env python3
"""One-command independent verification for dna-minimizer-certs:
1. V1 & blind V2 self-tests.
2. All 5 certified single-strand non-canonical DNA minimizer witnesses (strictly enforcing mode == "minimizer").
3. Negative regression test rejecting a non-minimizer forward scheme f'(s) = 1 - f(reverse(s)) scoring 616 on (4,3,2).
4. All 5 pinned GreedyMini (OrensteinLab/Minimizers) baselines + bit-for-bit provenance reconstruction.
5. 24-encoding non-product check across all 5 witnesses.
"""
from __future__ import annotations

import json
import os
import pathlib
import subprocess
import sys
import tempfile

BASE = pathlib.Path(__file__).resolve().parent
V1 = BASE / "verifiers" / "verifier_v1.py"
V2 = BASE / "verifiers" / "verifier_v2.py"

WITNESSES = [
    ("dna_4_3_2_exact_616.json", 4, 3, 2, 616, 616, True),
    ("dna_4_4_3_exact_7024.json", 4, 4, 3, 7024, 7024, True),
    ("dna_4_5_2_exact_9364.json", 4, 5, 2, 9364, 9364, True),
    ("dna_4_5_4_best87385.json", 4, 5, 4, 87385, 87384, False),
    ("dna_4_6_5_chunk2.json", 4, 6, 5, 1143921, 1143904, False),
]

BASELINES = [
    ("greedymini_lift_4_3_2.json", 4, 3, 2, 624),
    ("greedymini_lift_4_4_3.json", 4, 4, 3, 7162),
    ("greedymini_lift_4_5_2.json", 4, 5, 2, 9408),
    ("greedymini_lift_4_5_4.json", 4, 5, 4, 87999),
    ("greedymini_lift_4_6_5.json", 4, 6, 5, 1153752),
]


def run_json(cmd: list[str]) -> dict:
    p = subprocess.run(cmd, capture_output=True, text=True, check=True)
    return json.loads(p.stdout)


def check_minimizer_file(path: pathlib.Path, sigma: int, k: int, w: int, exp_num: int, exp_lb: int | None, exact: bool) -> tuple[bool, dict, dict]:
    r1 = run_json([sys.executable, str(V1), "--verify", str(path)])
    r2 = run_json([sys.executable, str(V2), "--verify", str(path)])
    n1 = r1.get("charged", r1.get("charged_contexts"))
    n2 = r2.get("charged", r2.get("charged_contexts"))
    lb1 = r1.get("c_bound", r1.get("kille_lower_bound_num"))
    lb2 = r2.get("c_bound", r2.get("kille_lower_bound_num"))
    ok = (
        r1.get("valid") is True
        and r2.get("valid") is True
        and r1.get("mode") == "minimizer"
        and r2.get("mode") == "minimizer"
        and r1.get("sigma") == r2.get("sigma") == sigma
        and r1.get("k") == r2.get("k") == k
        and r1.get("w") == r2.get("w") == w
        and n1 == n2 == exp_num
        and (exp_lb is None or (lb1 == exp_lb and lb2 == exp_lb))
        and (not exact or n1 == exp_lb)
    )
    return ok, r1, r2


def check_reject_non_minimizer_forward_scheme() -> None:
    """Confirm non-minimizer forward scheme f'(s) = 1 - f(reverse(s)) scoring 616 on (4,3,2) is rejected."""
    w432 = json.loads((BASE / "witnesses" / "dna_4_3_2_exact_616.json").read_text(encoding="utf-8"))
    rank = w432["rank"]
    sigma, k, w = 4, 3, 2
    n_win = sigma ** (w + k - 1)
    f = [0 if rank[win // sigma] <= rank[win % (sigma ** k)] else 1 for win in range(n_win)]

    def rev_win(x: int) -> int:
        out = 0
        for _ in range(w + k - 1):
            out = out * sigma + (x % sigma)
            x //= sigma
        return out

    f_prime = [1 - f[rev_win(win)] for win in range(n_win)]
    assert f_prime[0] == 1, "constant window 0000 must pick 1 (impossible for leftmost-tie minimizer)"
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
        json.dump({"sigma": sigma, "k": k, "w": w, "forward_picks": f_prime, "claimed_charged": 616}, tf)
        tmp_path = pathlib.Path(tf.name)
    try:
        ok, r1, r2 = check_minimizer_file(tmp_path, 4, 3, 2, 616, 616, True)
        assert r1["mode"] == "forward" and r2["mode"] == "forward"
        assert ok is False, "Erroneously accepted a non-minimizer forward scheme!"
    finally:
        os.unlink(tmp_path)
    print("  Negative control (non-minimizer forward scheme f'(s)=1-f(rev(s)) scoring 616): REJECTED -> PASS")


def main() -> int:
    print("=== 1. Verifier self-tests (V1 & blind V2) ===")
    subprocess.run([sys.executable, str(V1), "--self-test"], check=True)
    subprocess.run([sys.executable, str(V2), "--self-test"], check=True)

    print("=== 2. Five certified DNA minimizer witnesses (V1 == blind V2, mode=='minimizer') ===")
    for fn, sigma, k, w, exp_num, exp_lb, exact in WITNESSES:
        ok, r1, r2 = check_minimizer_file(BASE / "witnesses" / fn, sigma, k, w, exp_num, exp_lb, exact)
        assert ok, (fn, r1, r2)
        print(f"  ({sigma},{k},{w}) {fn}: mode={r1['mode']}/{r2['mode']} V1={exp_num} V2={exp_num} LB={exp_lb} gap={exp_num - exp_lb} PASS")
    check_reject_non_minimizer_forward_scheme()

    print("=== 3. Five pinned GreedyMini baselines + bit-for-bit provenance check ===")
    subprocess.run([sys.executable, str(BASE / "baselines" / "reproduce_baselines.py")], check=True)
    for fn, sigma, k, w, exp_num in BASELINES:
        ok, r1, r2 = check_minimizer_file(BASE / "baselines" / fn, sigma, k, w, exp_num, None, False)
        assert ok, (fn, r1, r2)
        print(f"  baseline {fn}: V1={exp_num} V2={exp_num} PASS")

    print("=== 4. 24-encoding non-product check ===")
    subprocess.run([sys.executable, str(BASE / "verifiers" / "check_non_product.py")], check=True)
    print("=== ALL DNA MINIMIZER CERTIFICATES & BASELINES VERIFIED (MINIMIZER MODE ENFORCED) ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
