#!/usr/bin/env python3
"""Verify that none of the certified DNA minimizer orders factorizes as a bit-plane product
under any of the 4! = 24 alphabet-to-2-bit bijections Sigma -> {0,1}^2."""
from __future__ import annotations

import itertools
import json
import pathlib
import sys


def is_bitplane_product(rank: list[int], k: int) -> tuple[bool, tuple[int, ...] | None]:
    n2 = 1 << k
    for perm in itertools.permutations((0, 1, 2, 3)):
        # Check if rank(x) // 2^k depends only on the high-bit projection under perm
        hi_map: dict[int, int] = {}
        ok = True
        for x, val in enumerate(rank):
            hi = 0
            for i in range(k - 1, -1, -1):
                d = (x >> (2 * i)) & 3
                hi = (hi << 1) | (perm[d] >> 1)
            q = val // n2
            prev = hi_map.get(hi)
            if prev is not None and prev != q:
                ok = False
                break
            hi_map[hi] = q
        if ok:
            return True, perm
    return False, None


def main() -> int:
    base = pathlib.Path(__file__).resolve().parent.parent / "witnesses"
    files = sorted(base.glob("dna_*.json"))
    assert files, f"no witnesses found in {base}"
    for p in files:
        d = json.loads(p.read_text(encoding="utf-8"))
        fac, perm = is_bitplane_product(d["rank"], d["k"])
        print(f"  {p.name}: factorizes_under_any_of_24_encodings={fac} ({perm})")
        if fac:
            print(f"ERROR: unexpected product factorization on {p.name}", file=sys.stderr)
            return 1
    print("ALL 5 DNA WITNESSES CONFIRMED NON-PRODUCT ACROSS ALL 24 ENCODINGS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
