# Pinned `GreedyMini` Baseline Provenance (`OrensteinLab/Minimizers`)

- **Upstream repository:** `https://github.com/OrensteinLab/Minimizers` (MIT License)
- **Pinned commit SHA:** `7b9430fce07a1fcf6b0fe023e9c7c135d6a5bf46`
- **Source file:** `lowest-density/binary/best-orders.csv` (`14,275,872` bytes, SHA-256 `57a369a010498cb6ab3ba0bce73ed015980a11a8c8c29f09d537db34e3e32313`)
- **Binary-to-DNA transform (`OrensteinLab/GreedyMini` README):**
  1. Encode DNA letters in 2-bit big-endian form (`A=00`, `C=01`, `G=10`, `T=11`).
  2. Extract the odd-bit string `o(x)` (`{A,G}->0`, `{C,T}->1`, bit 0 of each letter) and even-bit string `e(x)` (`{A,C}->0`, `{G,T}->1`, bit 1 of each letter).
  3. Rank all `4^k` DNA `k`-mers by `(0, uhs_index(o(x)), e(x), o(x))` when `o(x)` belongs to the prioritized binary UHS prefix from `best-orders.csv`, and `(1, 0, e(x), o(x))` for unprioritized binary `k`-mers tied at the tail.

Note that this `GreedyMini` odd-bit UHS + even-bit lexicographic extension is distinct from the full binary self-product lift `rank(x) = 2^k * pi(phi(x)) + pi(psi(x))` analyzed separately in Section 3 of `paper/main.pdf`.

Run `python3 baselines/reproduce_baselines.py` to verify 100% bit-for-bit reconstruction of all five baseline JSON files (`624`, `7,162`, `9,408`, `87,999`, `1,153,752`).
