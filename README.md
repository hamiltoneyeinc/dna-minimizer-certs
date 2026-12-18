# DNA Minimizer Orders Meeting the Forward-Scheme Lower Bound: Three Optimal and Two Near-Optimal Certificates

**Author:** Christopher Hamilton (Independent Researcher, ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615))  
**Contact:** `christopherhamiltonresearch@gmail.com`  
**Zenodo DOI (`v1.2.0`):** [`10.5281/zenodo.25334737`](https://doi.org/10.5281/zenodo.25334737) (Concept DOI: [`10.5281/zenodo.24637267`](https://doi.org/10.5281/zenodo.24637267); previous `v1.1.0`: [`10.5281/zenodo.24755036`](https://doi.org/10.5281/zenodo.24755036))  
**Preprint PDF (11 pages, v1.2.0):** [`paper/main.pdf`](paper/main.pdf) (SHA-256 `1238b879c46794bed55ece1aca12c5903a59685d2181878e8b251cf85382113d`; [LaTeX source](paper/main.tex), [bibliography](paper/references.bib), [figure script](paper/make_figures.py))  
**Audit:** [AUDIT.md](AUDIT.md) | **Overview:** https://hamiltoneyeinc.github.io/posts/secp256k1-dna-minimizers-ramsey-20261128/  
**Companion lower-bound paper ($k \not\equiv 1 \pmod w$):** [`forward-sampling-bounds`](https://github.com/hamiltoneyeinc/forward-sampling-bounds) ([DOI `10.5281/zenodo.25392131`](https://doi.org/10.5281/zenodo.25392131))

## Abstract

A minimizer samples one k-mer from every window of w consecutive k-mers, and its density sets the size of the resulting index. Kille et al. (2025) proved a lower bound on the density of every forward sampling scheme, a class that contains all minimizers. This paper gives five explicit orders on DNA k-mers with k ≡ 1 (mod w) and certifies their exact charged-context counts by computer. Three orders meet the bound and are therefore optimal among all forward schemes: 616 of 1,024 contexts at (k,w)=(3,2), 7,024 of 16,384 at (4,3), and 9,364 of 16,384 at (5,2). Two more orders come close: 87,385 of 262,144 contexts at (5,4), one above the bound, and 1,143,921 of 4,194,304 at (6,5), seventeen above it. At (5,4) a single cycle of nine contexts carries the whole excess. All five orders use fewer charged contexts than DNA orders lifted from pinned GreedyMini binary orders, and none is a bit-plane product under any of the 24 encodings of nucleotides as bit pairs. Two separately written Python verifiers agree on every count. A Lean 4 package proves the three optimal counts and shows that all five rank tables are bijections. The two near-optimal counts rest on the Python verifiers alone. The results concern uniform random single-stranded sequences with leftmost tie-breaking.

## Certified Witnesses

| `(sigma, k, w)` | Witness | Total `4^(k+w)` | Kille LB | Pinned GreedyMini Baseline | **Ours** | Gap | Exact Density & Status |
|---|---|---:|---:|---:|---:|---:|---|
| `(4, 3, 2)` | `witnesses/dna_4_3_2_exact_616.json` | `1,024` | `616` | `624` | **`616`** | **`0`** | `77/128 = 0.6015625` (Exact forward-scheme optimum*) |
| `(4, 4, 3)` | `witnesses/dna_4_4_3_exact_7024.json` | `16,384` | `7,024` | `7,162` | **`7,024`** | **`0`** | `439/1,024 = 0.4287109` (Exact forward-scheme optimum) |
| `(4, 5, 2)` | `witnesses/dna_4_5_2_exact_9364.json` | `16,384` | `9,364` | `9,408` | **`9,364`** | **`0`** | `2,341/4,096 = 0.5715332` (Exact forward-scheme optimum*) |
| `(4, 5, 4)` | `witnesses/dna_4_5_4_best87385.json` | `262,144` | `87,384` | `87,999` | **`87,385`** | **`+1`** | `0.3333473` (Upper-bound witness, optimality open; `-614` vs baseline; `29,119/29,120` nine-cycles tight) |
| `(4, 6, 5)` | `witnesses/dna_4_6_5_chunk2.json` | `4,194,304` | `1,143,904` | `1,153,752` | **`1,143,921`** | **`+17`** | `0.2727320` (Upper-bound witness, optimality open; `-9,831` vs baseline) |

*Kille et al. (*Bioinformatics* 2025, `10.1093/bioinformatics/btae736`, `treangenlab/sampling-scheme-analysis` commit `0552731d`) archived Gurobi integer-programming logs attaining `616` at `(3,2)` and `9,364` at `(5,2)` for general forward schemes, and reaching `7,026` at the time limit at `(4,3)` without a saved solution file. Our witnesses are pure linear-order minimizers. Shur (`arXiv:2506.05277`) covers DNA up to `k = 2`; `OptMini` is separate software (`OrensteinLab/OptMini`). Pinned baselines (`baselines/greedymini_lift_*.json`) lift the first listed binary orders from `OrensteinLab/Minimizers` commit `7b9430fc` (`lowest-density/binary/best-orders.csv`, SHA-256 `57a369a0...32313`; Golan et al., *Bioinformatics* 2025, `10.1093/bioinformatics/btaf251`).

## Non-Product Structure & Lift Notes

- Testing all `4! = 24` alphabet bijections `Sigma -> {0,1}^2` confirms none of our five certified DNA rank arrays factorizes as a bit-plane product (`verifiers/check_non_product.py`).
- Exhaustive enumeration over all `8! = 40,320` binary `(2,3,2)` orders (reverified by `paper/make_figures.py`) shows `1,872` of `3,668` optimal binary orders (density `20/32`) self-product lift to exact `(4,3,2) = 616`. For `w >= 3`, empirical simulated annealing over self-product lifts reached minimum gaps of `+2` (`7,026`), `+66` (`87,450`), and `+848` (`1,144,752`); the annealing program and logs are not archived and no impossibility is claimed.

## Lean 4 Kernel Verification (Zero Mathlib)

The standalone pure Lean 4 (`v4.33.1`, `Init` only, zero Mathlib, zero `sorry`, zero `native_decide`, axioms `[propext, Quot.sound]` only, zero axioms for `kille_values_dna`) package in [`lean/`](lean/) proves 13 audited theorems recorded in [`lean/AXIOM_AUDIT.txt`](lean/AXIOM_AUDIT.txt):
- `windowPick_spec`, `minimizer_is_forward`, `kille_values_dna`, `isBijection_of_MSB`, `chargedChunkMSB_eq_chargedCount` (`lean/DnaMinimizerCerts/Defs.lean`);
- `dna_4_3_2_isBijection`, `dna_4_4_3_isBijection`, `dna_4_5_2_isBijection`, `dna_4_5_4_isBijection`, `dna_4_6_5_isBijection` (`lean/DnaMinimizerCerts/Witnesses.lean`): strict bijection validity for all five DNA minimizer witnesses;
- `dna_4_3_2_exact_kille` (`616/1024`), `dna_4_4_3_exact_kille` (`7024/16384`), and `dna_4_5_2_exact_kille` (`9364/16384`): exact cyclic charged-context counts matching `kille_values_dna` (gap `0`). Counts for `(5,4)` and `(6,5)` rest on `V1` and `V2` alone.

```bash
cd lean
lake build
lake env lean AxiomAudit.lean
```

## One-Command Independent Verification

```bash
sha256sum -c --strict SHA256SUMS
python3 baselines/reproduce_baselines.py
python3 verify_all.py
python3 paper/make_figures.py
(cd paper && SOURCE_DATE_EPOCH=1797465600 make && make clean-aux)
```

`verify_all.py` runs both Python verifiers' `--self-test` suites (`V1` direct enumeration and `V2` blind de Bruijn walk identity), verifies all five witnesses and five pinned baselines under `V1 == V2`, rejects the reversed forward scheme (`f'(s) = 1 - f(reverse(s))`) under `mode == "minimizer"`, and runs the 24-encoding non-product check. `paper/make_figures.py` additionally verifies the single excess nine-cycle `AAAGAGAAG` at `(5,4)`, the `8!` binary enumeration, and exact consistency between Lean and JSON rank tables.

## Licensing & Disclosure

- **Verifiers and scripts:** MIT License ([LICENSE](LICENSE)).
- **Certified witnesses, baselines, Lean 4 proofs, tables, and manuscript (`paper/main.pdf`):** CC-BY-4.0 ([LICENSE-DATA](LICENSE-DATA)). *(Note: `v1.1.0` Zenodo metadata listed Lean proofs under MIT, while `LICENSE-DATA` lists them under CC-BY-4.0; `v1.2.0` follows `LICENSE-DATA`.)*
- **Disclosure:** Optimality holds over all single-strand forward sampling schemes under uniform i.i.d. DNA sequences and leftmost tie-breaking for `(4,3,2)`, `(4,4,3)`, and `(4,5,2)` only; `(4,5,4)` and `(4,6,5)` are upper-bound witnesses (optimality open). Not formally peer reviewed. AI tools assisted with software implementation, verification scripting, and manuscript preparation. Every reported result passed independent deterministic checks, and the author takes full responsibility for all claims.

## Release History

- **v1.2.0** (2026-12-17, `10.5281/zenodo.25334737`): Revises the manuscript presentation (11 pages, two pure vector figures via `paper/make_figures.py`), documents the 13 audited Lean 4 theorems, and records all `v1.1.0` documentation corrections in Table 8 while preserving all witnesses, baselines, verifiers, and Lean proofs byte-for-byte.
- **v1.1.0** (2026-11-30, `10.5281/zenodo.24755036`): Added standalone zero-Mathlib Lean 4 package (`lean/DnaMinimizerCerts`).
- **v1.0.0** (2026-11-28): Initial release of five dual-verified DNA minimizer witnesses and pinned GreedyMini baselines.

## Citation (BibTeX)

```bibtex
@software{hamilton2026dnaminimizers,
  author  = {Hamilton, Christopher},
  title   = {DNA Minimizer Orders Meeting the Forward-Scheme Lower Bound: Three Optimal and Two Near-Optimal Certificates},
  year    = {2026},
  version = {1.2.0},
  doi     = {10.5281/zenodo.25334737},
  url     = {https://github.com/hamiltoneyeinc/dna-minimizer-certs}
}
```
