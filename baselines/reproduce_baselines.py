#!/usr/bin/env python3
"""Reproduce and verify all 5 pinned GreedyMini (OrensteinLab/Minimizers) binary-to-DNA baseline JSONs.

Upstream provenance:
- Repository: https://github.com/OrensteinLab/Minimizers (MIT)
- Pinned commit: 7b9430fce07a1fcf6b0fe023e9c7c135d6a5bf46
- Source file: lowest-density/binary/best-orders.csv
- Source SHA-256: 57a369a010498cb6ab3ba0bce73ed015980a11a8c8c29f09d537db34e3e32313
- Transform (OrensteinLab/GreedyMini README): encode DNA letters A=00, C=01, G=10, T=11;
  split each k-mer into odd bits o(x) in {0,1}^k (purine {A,G}->0, pyrimidine {C,T}->1)
  and even bits e(x) in {0,1}^k ({A,C}->0, {G,T}->1). Order k-mers by:
    (0, uhs_index(o(x)), e(x), o(x))  if o(x) is in the prioritized binary UHS prefix, else
    (1, 0, e(x), o(x))                for unprioritized binary k-mers tied at the tail.
"""
from __future__ import annotations

import json
import pathlib

BASE = pathlib.Path(__file__).resolve().parent
SPECS = [
  {
    "file": "greedymini_lift_4_3_2.json",
    "k": 3,
    "w": 2,
    "claimed_charged": 624,
    "uhs_ints": [
      3,
      2,
      0,
      6,
      7
    ]
  },
  {
    "file": "greedymini_lift_4_4_3.json",
    "k": 4,
    "w": 3,
    "claimed_charged": 7162,
    "uhs_ints": [
      1,
      4,
      0,
      5,
      14,
      7,
      6,
      15
    ]
  },
  {
    "file": "greedymini_lift_4_5_2.json",
    "k": 5,
    "w": 2,
    "claimed_charged": 9408,
    "uhs_ints": [
      10,
      11,
      26,
      14,
      27,
      6,
      25,
      9,
      2,
      8,
      30,
      24,
      15,
      3,
      0,
      31
    ]
  },
  {
    "file": "greedymini_lift_4_5_4.json",
    "k": 5,
    "w": 4,
    "claimed_charged": 87999,
    "uhs_ints": [
      1,
      14,
      30,
      24,
      8,
      0,
      9,
      10,
      13,
      11,
      12,
      15,
      31
    ]
  },
  {
    "file": "greedymini_lift_4_6_5.json",
    "k": 6,
    "w": 5,
    "claimed_charged": 1153752,
    "uhs_ints": [
      50,
      30,
      40,
      6,
      2,
      22,
      14,
      0,
      18,
      34,
      38,
      24,
      46,
      42,
      26,
      54,
      31,
      17,
      20,
      10,
      32,
      16,
      52,
      48,
      58,
      56,
      60,
      62,
      63
    ]
  }
]


def build_greedymini_dna_rank(k: int, uhs_ints: list[int]) -> list[int]:
    uhs_pos = {u: idx for idx, u in enumerate(uhs_ints)}
    keys = []
    for y in range(4 ** k):
        o = e = 0
        for pos in range(k):
            dig = (y >> (2 * (k - 1 - pos))) & 3
            e = (e << 1) | ((dig >> 1) & 1)
            o = (o << 1) | (dig & 1)
        if o in uhs_pos:
            keys.append(((0, uhs_pos[o], e, o), y))
        else:
            keys.append(((1, 0, e, o), y))
    keys.sort()
    rank = [0] * (4 ** k)
    for new_r, (_, y) in enumerate(keys):
        rank[y] = new_r
    return rank


def main() -> int:
    for s in SPECS:
        rebuilt = build_greedymini_dna_rank(s["k"], s["uhs_ints"])
        got = json.loads((BASE / s["file"]).read_text(encoding="utf-8"))
        assert got["rank"] == rebuilt, f"Mismatch on {s['file']}"
        print(f"PASS {s['file']}: exact GreedyMini odd-bit UHS ({len(s['uhs_ints'])}/{1<<s['k']}) + even-bit lex match (charged={s['claimed_charged']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
