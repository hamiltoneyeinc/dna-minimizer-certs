# DNA Minimizer Orders Meeting the Kille Forward-Scheme Lower Bound (`sigma = 4`)

**Author:** Christopher Hamilton, O.D. (Independent Researcher)  
**Contact:** `christopherhamiltonresearch@gmail.com`  
**Zenodo DOI (`v1.0.0`):** [`10.5281/zenodo.24637268`](https://doi.org/10.5281/zenodo.24637268)  
**Manuscript:** [paper/main.pdf](paper/main.pdf) | **Audit:** [AUDIT.md](AUDIT.md) | **Overview:** https://hamiltoneyeinc.github.io/posts/secp256k1-dna-minimizers-ramsey-20261128/

Five dual-verified single-strand, non-canonical native DNA (`sigma = 4`) `k`-mer minimizer orders (`k = 1 mod w`, strict bijections on `0..4^k-1`) evaluated under exact cyclic charged-context density on uniform i.i.d. DNA sequences with leftmost tie-breaking. Two clean-room verifiers (`verifiers/verifier_v1.py` and blind de Bruijn walk-identity `verifiers/verifier_v2.py`) certify all five witnesses while strictly enforcing `mode == "minimizer"` and rejecting non-minimizer forward schemes (`f'(s) = 1 - f(reverse(s))` negative test in `verify_all.py`).

## Certified Witnesses

| `(sigma, k, w)` | Witness | Total `4^(k+w)` | Kille LB | Pinned GreedyMini Baseline | **Ours** | Gap | Exact Density & Status |
|---|---|---:|---:|---:|---:|---:|---|
| `(4, 3, 2)` | `witnesses/dna_4_3_2_exact_616.json` | `1,024` | `616` | `624` | **`616`** | **`0`** | `77/128 = 0.6015625` (Exact forward-scheme optimum*) |
| `(4, 4, 3)` | `witnesses/dna_4_4_3_exact_7024.json` | `16,384` | `7,024` | `7,162` | **`7,024`** | **`0`** | `439/1,024 = 0.4287109` (Exact forward-scheme optimum) |
| `(4, 5, 2)` | `witnesses/dna_4_5_2_exact_9364.json` | `16,384` | `9,364` | `9,408` | **`9,364`** | **`0`** | `2,341/4,096 = 0.5715332` (Exact forward-scheme optimum*) |
| `(4, 5, 4)` | `witnesses/dna_4_5_4_best87385.json` | `262,144` | `87,384` | `87,999` | **`87,385`** | **`+1`** | `0.3333473` (Upper-bound witness, optimality open; `-614` vs baseline; `29,119/29,120` pure 9-cycles tight) |
| `(4, 6, 5)` | `witnesses/dna_4_6_5_chunk2.json` | `4,194,304` | `1,143,904` | `1,153,752` | **`1,143,921`** | **`+17`** | `0.2727320` (Upper-bound witness, optimality open; `-9,831` vs baseline) |

*Kille et al. (*Bioinformatics* 2025, `10.1093/bioinformatics/btae736`, `treangenlab/sampling-scheme-analysis`) previously archived exact ILP **forward sampling scheme** lookup tables attaining `77/128` for `(4,3,2)` and `2,341/4,096` for `(4,5,2)`. Our witnesses are pure linear-order **minimizers**. Shur's exact DP `OptMini` (`arXiv:2506.05277`) stops at DNA `k = 2`. Pinned baselines (`baselines/greedymini_lift_*.json`) reproduce `OrensteinLab/Minimizers` commit `7b9430fce07a1fcf6b0fe023e9c7c135d6a5bf46` (`lowest-density/binary/best-orders.csv`, SHA-256 `57a369a0...32313`) under `GreedyMini`'s documented odd-bit UHS + even-bit lexicographic extension (see `baselines/PROVENANCE.md` and `baselines/reproduce_baselines.py`; Golan et al., `bioRxiv` 2024 / *Bioinformatics* 2025, `10.1101/2024.10.28.620726`).

## Non-Product Structure & Lift Notes

- Testing all `4! = 24` alphabet bijections `Sigma -> {0,1}^2` confirms none of our five certified DNA rank arrays factorizes as a bit-plane product (`verifiers/check_non_product.py`).
- Separately from `GreedyMini`'s odd-bit UHS + even-bit lexicographic extension, exhaustive enumeration over all `8! = 40,320` binary `(2,3,2)` orders shows `1,872` of `3,668` exact binary orders (density `20/32`) self-product lift to exact `(4,3,2) = 616`. For `w >= 3`, bounded simulated-annealing search over self-product lifts reached minimum gaps of `+2` (`7,026`), `+66` (`87,450`), and `+848` (`1,144,752`) — empirical evidence only; no impossibility claim.

## Lean 4 Kernel Verification (`v1.1.0`, Zero Mathlib)

The standalone pure Lean 4 (`v4.33.1`, `Init` only — zero Mathlib, zero `sorry`, zero `native_decide`, zero `Classical.choice`: axioms `[propext, Quot.sound]` only) package in [`lean/`](lean/) formally proves:
- `minimizer_is_forward`: every linear-order minimizer is a valid forward sampling scheme for all `k`, `w >= 2`, and rank functions;
- `dna_4_3_2_bijection` .. `dna_4_6_5_bijection`: strict bijection validity for all five DNA minimizer witnesses;
- `dna_4_3_2_exact_kille` (`616/1024`), `dna_4_4_3_exact_kille` (`7024/16384`), and `dna_4_5_2_exact_kille` (`9364/16384`): exact cyclic charged-context counts matching the Kille forward-scheme lower bound (`kille_values_dna`, gap `0`).

```bash
cd lean
lake build
lake env lean AxiomAudit.lean
```

Full axiom output across all 13 audited theorems is recorded in [`lean/AXIOM_AUDIT.txt`](lean/AXIOM_AUDIT.txt).

## One-Command Independent Verification

```bash
sha256sum -c --strict SHA256SUMS
python3 baselines/reproduce_baselines.py
python3 verify_all.py
```

`verify_all.py` runs both verifiers' `--self-test` suites, verifies all 5 certified witnesses and all 5 pinned baselines under `V1 == blind V2`, checks permutation validity and Kille bounds independently, confirms the single excess 9-cycle `AAAGAGAAG` on `(4,5,4)`, and runs the 24-encoding non-product check.

## Licensing & Disclosure

- **Verifiers and scripts:** MIT License ([LICENSE](LICENSE)).
- **Certified witnesses, baselines, and manuscript (`paper/main.pdf`):** CC-BY-4.0 ([LICENSE-DATA](LICENSE-DATA)).
- **Disclosure:** Optimality holds over all single-strand forward sampling schemes (and hence all linear-order minimizers) under uniform i.i.d. DNA sequences and leftmost tie-breaking for `(4,3,2)`, `(4,4,3)`, and `(4,5,2)` only; `(4,5,4)` and `(4,6,5)` are dual-verified upper-bound witnesses (optimality open). Cloud-hosted AI systems (Gemini 4 Neon, OpenAI Codex/GPT-6.2, Claude Opus 5.5) assisted with search, verification, and drafting; not formally peer reviewed.

## Citation (BibTeX)

```bibtex
@software{hamilton2026dnaminimizers,
  author  = {Hamilton, Christopher},
  title   = {Single-Strand DNA Minimizer Orders Meeting the Kille Forward-Scheme Lower Bound (sigma = 4)},
  year    = {2026},
  version = {1.1.0},
  doi     = {10.5281/zenodo.24637268},
  url     = {https://github.com/hamiltoneyeinc/dna-minimizer-certs}
}
```
