# Audit Trail — Single-Strand DNA Minimizer Certificates (`sigma = 4`)

## Dual-Verifier Architecture
1. **`verifiers/verifier_v1.py` (`sha256: b1c5fb59d1d5adb094ab7d64860d196bf1d25d79db3c0b2b49fbba3afedbba66`):** Direct exact cyclic context enumeration over all `4^(k+w)` contexts (drafted with an AI coding tool).
2. **Blind `verifiers/verifier_v2.py` (`sha256: d2807424b8e8932c2244dccae85716c68f878797b0db0fb358be1734afbe297e`):** Independent de Bruijn $`L_j(y) R_{w-j}(y)`$ walk-counting identity authored solely from the mathematical specification (drafted with a second AI tool from a different vendor) without viewing solver or V1 code.

Both verifiers pass `--self-test` (including exact arithmetic checks `rank[y] = (5y + 3) mod 4^k` -> `706` and `8,673`, Kille bound cross-checks, and tampered-permutation rejection) and agree identically across all 5 certified single-strand, non-canonical witnesses and all 5 pinned reproduced `OrensteinLab/Minimizers` (`GreedyMini`) binary-to-DNA baselines.

## Minimizer-Mode Enforcement & Forward-Scheme Negative Control
`verify_all.py` enforces `mode == "minimizer"` on every witness across both `V1` and blind `V2` and includes a dedicated negative regression test constructing a non-minimizer forward sampling scheme $`f'(s) = 1 - f(\mathrm{reverse}(s))`$ on `(4,3,2)` that also scores `616 / 1,024` (`gap 0`). `verify_all.py` confirms that both verifiers reject the non-minimizer forward scheme under minimizer verification while accepting our genuine linear-order minimizer witnesses.

## Certified Witness Digests
- `witnesses/dna_4_3_2_exact_616.json`: `98fc40de1ce3145c9a304aa5b9757aabf70b2bd16dceb13ad058fc0d648e0806` (`616/1,024`, gap `0`, exact forward-scheme optimum)
- `witnesses/dna_4_4_3_exact_7024.json`: `2dc9261f03d791211cd346213d1e350926587a9af54fa3e27c62e86111e1728e` (`7,024/16,384`, gap `0`, exact forward-scheme optimum)
- `witnesses/dna_4_5_2_exact_9364.json`: `bf1701d37a27d2d273bd2891b2c8e83239ea447a9eb5b446da7bfd449d393e9b` (`9,364/16,384`, gap `0`, exact forward-scheme optimum)
- `witnesses/dna_4_5_4_best87385.json`: `19067b1012abd3660fc31ee0f1618ea17a11a8336c5b2e51280f5b2b89892e5b` (`87,385/262,144`, gap `+1`, upper-bound witness; optimality open)
- `witnesses/dna_4_6_5_chunk2.json`: `20cdafaf32649f21083b2b29892279334f03b69a92242383fce2c7c243c62972` (`1,143,921/4,194,304`, gap `+17`, upper-bound witness; optimality open)

## Negative / Falsified Conjecture Log
- A tool-less ideation pass conjectured that binary-to-DNA self-product lifts attain exact optimality for `w >= 3`. Exhaustive `8!` enumeration confirmed `1,872 / 3,668` exact `(2,3,2)` binary orders lift to `(4,3,2) = 616` (`w = 2`), whereas bounded simulated-annealing search over self-product lifts for `w >= 3` reached minimum gaps of `+2`, `+66`, and `+848` (empirical evidence only; no impossibility claim). Testing all `24` letter-to-bit-pair bijections confirms none of our five certified DNA witnesses factorizes as a bit-plane product.
