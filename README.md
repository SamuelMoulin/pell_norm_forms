# Pell Norm Forms: Computational, Algebraic, and Analytic Arithmetic (`OEIS A395408`)

[![OEIS](https://img.shields.io/badge/OEIS-A395408-blue)](https://oeis.org/A395408)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Arithmetic](https://img.shields.io/badge/Arithmetic-100%25%20Integer%20(Zero--Float)-critical)](#methodological-safeguards--zero-float-policy)
[![Zenodo Monograph](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.22778419-blue)](https://doi.org/10.5281/zenodo.22778419)
[![CI](https://github.com/SamuelMoulin/pell_norm_forms/actions/workflows/ci.yml/badge.svg)](https://github.com/SamuelMoulin/pell_norm_forms/actions/workflows/ci.yml)

This repository contains the computational sieves, deterministic algebraic audit scripts, Lean 4 formalizations, execution logs, and primality certificates supporting the research program on the Pell norm form sequence

<p align="center">
  <b><i>D<sub>k</sub></i> = <i>P<sub>k</sub></i><sup>2</sup> − 2 = N<sub>ℚ(√2)/ℚ</sub>(<i>P<sub>k</sub></i> + √2) &emsp; (<i>k</i> ≥ 1; prime values catalogued as OEIS A395408),</b>
</p>

its half-companion dual <i>E<sub>k</sub></i> = <i>H<sub>k</sub></i><sup>2</sup> − 2 (<i>E<sub>k</sub></i> = 2<i>D<sub>k</sub></i> + 1 for odd <i>k</i>), and its universal generalization <i>D<sub>k</sub></i><sup>(<i>d</i>)</sup> = <i>y<sub>k</sub></i><sup>2</sup> − <i>d</i> across all real quadratic fields ℚ(√<i>d</i>).

Every numerical sieve and modular detector in this codebase is engineered for **strict integer arithmetic** (`uint64_t`, `__int128`, GMP `mpz_t`, and exact rational/symbolic verification in ℤ[<i>ℓ</i>]). Floating-point types (`float`, `double`) and `<math.h>` routines are excluded from all deterministic sieves and algebraic detectors to prevent precision drift.

---

## Key Results Summary (Unconditional Special-Prime Prefactors & GRH-Conditional δ₂)

We enforce strict epistemic status labels across the entire corpus: **`[P]`** algebraically proven, **`[D]`** natural density proven unconditionally via Dirichlet–Chebotarev and finite-tail bounds, **`[H]`** infinite-product Artin–Hooley–Stephens heuristic (rigorous under GRH), and **`[M]`** empirically measured in pure integer arithmetic with binomial standard error.

| Quantity / Structural Statement | Exact Closed Form / Value | Epistemic Status | Primary Reference |
| :--- | :--- | :---: | :--- |
| Certified prime values of <i>D<sub>k</sub></i> = <i>P<sub>k</sub></i><sup>2</sup> − 2 (`OEIS A395408`, <i>k</i> ≤ 10,000) | <i>D</i><sub>2</sub> = 2 + 15 odd indices up to <i>k</i> = 3663 (2,804 digits) | **`[P]`** (APR-CL / ECPP; Lean 4 primality proofs of <i>D</i><sub>3</sub>, <i>D</i><sub>5</sub>, <i>D</i><sub>7</sub> and, by Pratt certificates, <i>D</i><sub>27</sub>, <i>D</i><sub>31</sub>, <i>D</i><sub>39</sub>, <i>D</i><sub>83</sub>, <i>D</i><sub>139</sub>; completeness of the census not formalized) | Paper 01, Tech Note 01 |
| Cyclotomic obstruction of generator 2 in ⟨2, ε, ξ, φ⟩ | 2 = (ζ<sub>8</sub> + ζ<sub>8</sub><sup>−1</sup>)<sup>2</sup>, 2ε<sup>2</sup> = (ζ<sub>16</sub> + ζ<sub>16</sub><sup>−1</sup>)<sup>4</sup> | **`[P]`** | **Canonical:** Tech Note 02 (v4.0, Prop. 5) |
| Abelian-subfield signature & 2-maximality of <i>W</i><sub>2</sub> = ⟨ε, ξ, φ⟩ | [<i>E<sub>n</sub></i>(<i>W</i><sub>2</sub><sup>1/2<sup><i>n</i></sup></sup>) : <i>E<sub>n</sub></i>] = 2<sup>3<i>n</i></sup> via (8, 4) real signatures | **`[P]`** | **Canonical:** Tech Note 02 (v4.0, Lem. 5, Thm. 1) |
| Unconditional 2-adic channel densities & parity coupling | <i>f</i><sub>2</sub><sup>(<i>E</i>)</sup> = 19/28, <i>f</i><sub>2</sub><sup>(<i>O</i>)</sup> = 17/28, <i>J</i><sub>1</sub> = 1/20, <i>f</i><sub>2</sub><sup>(<i>E</i>∩<i>O</i>)</sup> = 21/40 | **`[P]+[D]`** | **Canonical:** Tech Note 02 (v4.0, Lem. 6, Thm. 2, Prop. 8); Paper 02 (v2.0, Thm. 2.3) |
| Modulo-24 deterministic lock on {χ<sub>2</sub> = χ<sub>3</sub> = 1} | <i>p</i> ≡ −1 (mod 24) ⟺ <i>s</i> = 1 ⟺ <i>s</i><sub>3</sub> = 0 (0 / 28,457 exc.); <i>p</i> ∣ <i>D<sub>k</sub></i>, <i>k</i> odd ⟹ <i>p</i> ≡ ±1 (mod 24) | **`[P]+[D]`** (class lock in Lean 4) | **Canonical:** Tech Note 02 (v4.0, Thm. 3); Paper 02 (v2.0, Thm. 2.1) |
| Linear disjointness of 2- and 3-adic Kummer towers | Gal(ℒ<sub><i>a</i>,<i>b</i></sub> / <i>B</i><sub><i>a</i>,<i>b</i></sub>) ≅ (ℤ/2<sup><i>a</i></sup>ℤ)<sup>3</sup> × ℤ/2ℤ × (ℤ/3<sup><i>b</i></sup>ℤ)<sup>3</sup> × ℤ/3ℤ | **`[P]+[D]`** (no GRH) | **Canonical:** Tech Note 02 (v4.0, Thms. 4–5) |
| Exact cross-tower couplings, <i>S<sub>w</sub></i>, & 10<sup>11</sup> joint table | κ<sub><i>O</i></sub> = 424/391, κ<sub>∩</sub> = 178/159, <i>j</i><sub>3</sub> = 53/60, <i>j</i><sub>5</sub> = 47/52, <i>S<sub>w</sub></i> = (1463/1612) Λ<sub>7</sub> | **`[P]+[D]`** (× **`[H]`** tail) | **Canonical:** Tech Note 02 (v4.0, Cors. 1–2); Paper 02 (v2.0, §3, App. A) |
| Generic joint factor (<i>ℓ</i> ≥ 7) & unified odd-<i>ℓ</i> correction | ν<sub><i>ℓ</i></sub> = 1 − <i>ℓ</i> / ((<i>ℓ</i> − 1)(<i>ℓ</i><sup>2</sup> + 1)), μ<sub><i>ℓ</i></sub> = 1 − <i>c<sub>ℓ</sub></i> <i>ℓ</i><sup>1−2<i>a</i></sup> / (<i>ℓ</i><sup>3</sup> − 1) | **`[P]`** formula / **`[H]`** tail | **Canonical:** Tech Note 02 (v4.0, Props. 1, 9); Paper 04 (v2.0, §5) |
| GRH-conditional global divisor density δ<sub>2</sub> of <i>D<sub>k</sub></i> = <i>P<sub>k</sub></i><sup>2</sup> − 2 | δ<sub>2</sub> = 0.223509 (at 2.5 × 10<sup>7</sup>: direct 0.223313, −0.59 SE; debiased 0.223477, −0.10 SE) | **`[P]+[D]`** × **`[H]`** (GRH, one-variable tail only; finite-level Euler factors `[P]`) + **`[M]`** | Tech Note 02 (v5.0, §6) |
| Modulo-12 covering partition of <i>H<sub>k</sub></i><sup>2</sup> + 6 | {5, 7} partitions ℤ/12ℤ (3 overlaps <i>k</i> ≡ 2 (mod 4)) | **`[P]`** (finite identity in Lean 4) | Paper 03 (v2.0, Thm. 3.2) |
| Odd-<i>ℓ</i> Kummer disjointness away from ramification (<i>ℓ</i> ≥ 7) | <i>k</i>(ζ<sub><i>ℓ</i><sup><i>n</i></sup></sub>, <i>W</i><sup>1/<i>ℓ</i><sup><i>n</i></sup></sup>) ∩ <i>N</i> = <i>k</i> for every Galois <i>N</i>/<i>k</i> unramified above <i>ℓ</i>; Λ<sub>5</sub>, Λ<sub>7</sub>, <i>N</i><sub>7</sub> truncated at any <i>Y</i> multiply unconditionally | **`[P]`** (+ **`[M]`** at <i>ℓ</i> = 7, 11, 13 up to 4 × 10<sup>8</sup>) | **Canonical:** Tech Note 02 (v5.0, Lem. 9, Cor. 3, Lem. 10) |
| Strong divisibility of <i>P<sub>k</sub></i> & prime divisors of <i>D<sub>k</sub></i> | gcd(<i>P<sub>m</sub></i>, <i>P<sub>n</sub></i>) = <i>P</i><sub>gcd(<i>m</i>,<i>n</i>)</sub>; <i>p</i> ∣ <i>D<sub>k</sub></i> ⟹ <i>p</i> ∤ <i>P</i><sub><i>k</i>±1</sub> | **`[P]`** (Lean 4) | Paper 05 (v2.0, §open problems); `Paper05_StrongDivisibility.lean` |
| Sophie Germain pairs (<i>D<sub>k</sub></i>, <i>E<sub>k</sub></i>) = (<i>P<sub>k</sub></i><sup>2</sup> − 2, <i>H<sub>k</sub></i><sup>2</sup> − 2) | Exactly 2 pairs (23, 47) (<i>k</i> = 3) and (28,559, 57,119) (<i>k</i> = 7) in <i>k</i> ≤ 10,000 | **`[P]+[M]`** (<i>k</i> ≤ 10,000) / Conjecture (BH) | Paper 03 (v2.0, §7) |

---

## Publications & Technical Notes (Zenodo DOIs)

This corpus is maintained as a **versioned living research repository on Zenodo** (preprints and technical notes evolving through tracked versions rather than journal-submitted snapshots). To prevent cross-version drift, each theorem has a **single canonical owner** listed in the Key Results Registry above (and Table 1 of Paper 05 v2.1). Inter-paper bibliographies cite the **concept DOI** of each record, which always resolves to its latest version; statement numbers cited as `(v2.0, Thm. …)` or `(v4.0, Thm. …)` are unchanged in the current versions (v2.1 and v5.0). The DOI of each specific version is listed for exact citation:

### Core Preprint Series & Monograph
| # | Title | Current version | Concept DOI (all versions) | Previous version DOI |
|---|---|---|---|---|
| Paper 01 | *Norm Forms of Pell Numbers: The Sequence P<sub>k</sub><sup>2</sup> − 2* | v1.1 | [`10.5281/zenodo.20271557`](https://doi.org/10.5281/zenodo.20271557) | v1.0: [`10.5281/zenodo.20271558`](https://doi.org/10.5281/zenodo.20271558) |
| Paper 02 | *Orbit Densities of the Pell Norm Form P<sub>k</sub><sup>2</sup> − 2: Unconditional Special-Prime Prefactors and 10<sup>11</sup> Sieve Validation* | v2.1 | [`10.5281/zenodo.22725255`](https://doi.org/10.5281/zenodo.22725255) | v2.0: [`10.5281/zenodo.25161586`](https://doi.org/10.5281/zenodo.25161586) |
| Paper 03 | *Structural Arithmetic of the Pell Norm Forms: Dualities, Covering Systems, and Sophie Germain Finiteness* | v2.1 | [`10.5281/zenodo.22723441`](https://doi.org/10.5281/zenodo.22723441) | v2.0: [`10.5281/zenodo.25162374`](https://doi.org/10.5281/zenodo.25162374) |
| Paper 04 | *Universal Generalization of Norm Forms over Real Quadratic Fields: Algebraic Factorization, Neighbor Splitting, and Cyclotomic Entanglement* | v2.1 | [`10.5281/zenodo.22725295`](https://doi.org/10.5281/zenodo.22725295) | v2.0: [`10.5281/zenodo.25162751`](https://doi.org/10.5281/zenodo.25162751) |
| Paper 05 (Monograph) | *Norm Forms of Second-Order Recurrences: A Unified Theory* | v2.1 | [`10.5281/zenodo.22778419`](https://doi.org/10.5281/zenodo.22778419) | v2.0: [`10.5281/zenodo.25163310`](https://doi.org/10.5281/zenodo.25163310) |

### Companion Technical Notes
| # | Title | Current version | Concept DOI (all versions) | Previous version DOI |
|---|---|---|---|---|
| Tech Note 01 | *A Computational Census of Prime Values of the Pell Norm Form P<sub>k</sub><sup>2</sup> − 2: NSW Reduction and Certified Primality to k = 10,000* (`OEIS A395408`) | v2.1 | [`10.5281/zenodo.22725175`](https://doi.org/10.5281/zenodo.22725175) | v2.0: [`10.5281/zenodo.25163545`](https://doi.org/10.5281/zenodo.25163545) |
| Tech Note 02 | *Special-Prime Corrections to the Divisor Density: Unification at odd ℓ, 2-maximality at ℓ = 2, Kummer-tower disjointness, and GRH-conditional assembly of δ<sub>2</sub>* | v5.0 | [`10.5281/zenodo.22776795`](https://doi.org/10.5281/zenodo.22776795) | v4.0: [`10.5281/zenodo.25163737`](https://doi.org/10.5281/zenodo.25163737) |

---

## Repository Architecture

To guarantee independent verification, executable scripts, deterministic V2/V4 audit suites, formal Lean 4 proofs, and immutable output logs are compartmentalized by paper:

```text
pell_norm_forms/
├── .github/
│   └── workflows/
│       └── ci.yml                            # Automated CI: zero-float C/Python audits + Lean 4 `lake build`
├── .gitattributes                            # Git LFS tracking rules (`*.zip`, `*.csv`)
├── .gitignore                                # Build, scratch & Lake artifact exclusions
├── scripts/
│   ├── Audit_V2_V4/                          # Special-Prime Prefactors & Zero-Float Audit Suite (Tech Note 02 v4.0 / Paper 02 v2.0)
│   │   ├── audit_lot4_deterministe.c         # Pure 64/128-bit integer Sylow & witness audit (zero float, up to X = 2.5e7)
│   │   ├── audit_lot4_symbolique.py          # Exact Z[l] factorization of nu_l, lattice sums, 10^24 fixed-point Euler tails
│   │   ├── audit_lot3_galois_disjointness.py # Exact cyclotomic dependencies, (8,4)/(8,8) signatures & witness certificates
│   │   ├── audit_table2_10e11.py             # Closed-form Q[Lambda_7, N_7] predictions & verification for Table 2 (10^11; [H] odd-order parity)
│   │   ├── check_disjointness_odd_ell.py     # [M] audit of odd-l disjointness (Tech Note 02 v5.0, §6.1; not in CI, ~1 min per run at 2e8)
│   │   └── check_tau3_ell7.c                 # [M] channel E at l = 7 vs (3/p) on fresh data up to 2e10 (Tech Note 02 v5.0, §6.1; integer only, not in CI, ~5 min)
│   ├── Paper_01/                             # Prime Values Census & Class Numbers
│   │   ├── generateur_diviseurs.c
│   │   ├── crible_nsw.c
│   │   ├── crible_nsw_omp.c
│   │   ├── generateur_certificats.gp
│   │   ├── Deploy.sh
│   │   ├── quadclassunit.py
│   │   ├── certify_class_numbers.gp          # h(D_k) with per-value status: [P] bnfcertify / [ERH] Bach bound
│   │   └── pell_lemma.c
│   ├── Paper_02/                             # Orbit Densities & 10^11 Hardware Sieve
│   │   ├── pell_orbits_v3.c                  # Segmented 10^11 joint-state OpenMP sieve
│   │   ├── pell_orbits_v2.c                  # Reconstructed single-allocation matrix sieve (intended for 10^9 `MAT_` lines)
│   │   ├── crible_unifie_p1_p7.c             # Reconstructed unified p ≡ ±1 (mod 8) Chebotarev sieve (intended for 10^11 `P_` lines)
│   │   ├── crible_densites_10e9.c            # Local 10^9 p ≡ 1 (mod 8) Sylow projection sieve
│   │   ├── sum_mats.py
│   │   ├── Pell_validation.py                # Re-indented reconstruction of archived predictor census (`sympy>=1.13`)
│   │   ├── analyser_grille_immersion.c
│   │   ├── croiser_kummer.py
│   │   ├── cartographie_pell.c
│   │   ├── fast_cartographie_pell.c
│   │   ├── moteur_csv.c
│   │   ├── extract2.py
│   │   ├── analyse_symboles.py
│   │   ├── exclusions.py
│   │   ├── modeles_kummer_chebotarev.py
│   │   └── pell_lemma.c
│   ├── Paper_03/                             # Structural Arithmetic & Sophie Germain Finiteness
│   │   ├── certificateur_pocklington.c
│   │   ├── purity_8192.py
│   │   ├── modulo.py
│   │   ├── constantes_asymptotiques.py
│   │   └── pell_lemma.c
│   ├── Paper_04/                             # Universal Generalization & Neighbor Splitting
│   │   ├── crible_fibonacci_lucas.c
│   │   ├── Pell_validation.py                # Re-indented reconstruction of archived predictor census (`sympy>=1.13`)
│   │   ├── analyser_immersion.c
│   │   ├── croiser_kummer.py
│   │   ├── dynamique_orbites.py
│   │   ├── exploration_systemes_couvrants.py
│   │   └── pell_lemma.c
│   ├── Paper_05/                             # Monograph Standalone Odd-k NSW Variant
│   │   ├── generateur_diviseurs.c
│   │   ├── crible_nsw_omp.c
│   │   ├── generateur_certificats.gp
│   │   └── Deploy.sh
│   └── Lean_Pratt/
│       ├── pratt_certificates.gp             # Recursive Pratt certificates (PARI/GP) re-checked by Lean (Paper01_PrattCertificates.lean)
│       └── gen_pratt_lean.py                 # Regenerates Paper01_PrattCertificates.lean from the PARI/GP output (byte-identical)
├── lean/                                     # Formal Machine-Checked Proofs (Lean 4 v4.36.0)
│   ├── lean-toolchain                        # Lean 4 toolchain pin (`leanprover/lean4:v4.36.0`)
│   ├── lakefile.toml                         # Lake package & Mathlib v4.36.0 configuration
│   ├── lake-manifest.json                    # Locked dependency manifest
│   ├── PellNormForms.lean                    # Root module importing Core + all Paper modules
│   └── PellNormForms/
│       ├── Core.lean
│       ├── Paper01_PellNormForms.lean
│       ├── Paper02_SpecialPrimesMod24.lean
│       ├── Paper03_StructuralArithmetic.lean
│       ├── Paper04_UniversalGeneralization.lean
│       ├── Paper05_NSWReduction.lean
│       ├── Paper01_PrattCertificates.lean    # Kernel-checked Pratt primality certificates for D_27, D_31, D_39, D_83, D_139
│       ├── Paper02_PrimeDivisorClasses.lean  # p | D_k ⟹ p ≡ ±1 (mod 8); odd k ⟹ ±1 (mod 24); even k ⟹ 1, 9, 31, 39 (mod 40)
│       └── Paper05_StrongDivisibility.lean   # gcd(P_m, P_n) = P_gcd(m,n) and rank-of-apparition constraints on D_k
├── proof_and_logs/                           # Immutable Data, Certificates & Execution Logs (Read-Only)
│   ├── Audit_V2_V4/
│   │   ├── check_disjointness_odd_ell_*.log  # l = 7, 11, 13 at X = 2e8; l = 7 at X = 4e8
│   │   └── check_tau3_ell7_X2e10.log         # channel E vs (3/p) at l = 7, cumulative counts up to X = 2e10
│   ├── Paper_01/
│   │   ├── Dk_composites_10k.txt             # Divisor extraction candidates list (`generateur_diviseurs.c`)
│   │   ├── colab_stdout_k10000.log           # OpenMP NSW sieve execution log (`crible_nsw_omp.c`)
│   │   ├── colab_stdout_k10000_seq.log       # Sequential NSW sieve baseline log (`crible_nsw.c`)
│   │   ├── colab_stdout_certificates.log     # APR-CL & ECPP certification tracker (all 16 primes)
│   │   ├── ECPP_Certificates.zip             # Complete 16-certificate PARI/GP archive (k = 2..3663; Git LFS)
│   │   ├── quadclassunit.log                 # Class number growth log for Q(sqrt(D_k))
│   │   ├── certify_class_numbers.log         # h(D_k) status log ([P] unconditional for k <= 7, [ERH] beyond)
│   │   └── stdout_pell_lemma.log             # Legendre cross-tabulation sanity check (`pell_lemma.c`)
│   ├── Paper_02/
│   │   ├── Details.txt                       # Manifest of 95,368 segments and paths up to 10^11
│   │   ├── matrice_complete.txt              # Aggregated 10^11 joint-state density matrix (N = 514,742,484)
│   │   ├── colab_stdout_densities.log        # Archived 10^11 Chebotarev log (`Commands:`/`Results:` + `P_` lines)
│   │   ├── colab_stdout_matrix.log           # Archived 10^9 channel-count log (`Commands:`/`Results:` + `MAT_` lines)
│   │   ├── cartographie_pell_1M.csv          # Baseline 10^6 orbital dataset (`moteur_csv.c`)
│   │   ├── cartographie_pell.csv             # Partial O(p) snapshot (interrupted at p = 14,117,111; 16,998,400 bytes)
│   │   ├── cartographie_pell_opt.csv         # Complete 10^8 BSGS orbital dataset (`fast_cartographie_pell.c`)
│   │   └── grille_immersion.csv              # Tonelli–Shanks immersion indices up to 10^8
│   ├── Paper_03/
│   │   ├── stdout_pocklington_k3000.log      # Sophie Germain Pocklington N-1 logs
│   │   ├── cartographie_pell.csv             # Partial O(p) snapshot duplicated from Paper_02 (truncated at p = 14,117,111)
│   │   └── cartographie_pell_opt.csv
│   ├── Paper_04/
│   │   ├── grille_immersion.csv
│   │   └── cartographie_pell_opt.csv
│   └── Paper_05/
│       ├── Dk_composites_10k.txt             # Archived copy of Paper_01/Dk_composites_10k.txt (`CANDIDAT_PRP` format)
│       ├── colab_stdout_k10000.log           # Archived copy of Paper_01/colab_stdout_k10000.log (`k : PRP` format)
│       ├── colab_stdout_certificates.log     # 9-certificate ECPP log (83 <= k <= 3663, `scripts/Paper_05/Deploy.sh`)
│       ├── ECPP_Certificates.zip             # 9-certificate ECPP archive (83 <= k <= 3663, `scripts/Paper_05/Deploy.sh`)
│       └── Dk_ECPP_certificates.zip          # Earlier 7-certificate ECPP archive (83 <= k <= 1151)
├── LICENSE
└── README.md
```

### Release `v2.1.0` (Paper 01 v1.1, Papers 02–05 v2.1, Tech Note 01 v2.1, Tech Note 02 v5.0)
- **Lean 4:** three new modules (`Paper01_PrattCertificates.lean`, `Paper02_PrimeDivisorClasses.lean`, `Paper05_StrongDivisibility.lean`); existing modules unchanged; `lake-manifest.json` unchanged (same Mathlib pin).
- **Class numbers:** `scripts/Paper_01/certify_class_numbers.gp` and its log give each <i>h</i>(<i>D<sub>k</sub></i>) with an explicit status (`[P]` via `bnfcertify` for <i>k</i> ≤ 7, `[ERH]` beyond).
- **Odd-<i>ℓ</i> disjointness audit:** `scripts/Audit_V2_V4/check_disjointness_odd_ell.py` with logs in `proof_and_logs/Audit_V2_V4/`; `scripts/Audit_V2_V4/check_tau3_ell7.c` (integer only) extends the channel-<i>E</i> test against (3/<i>p</i>) at <i>ℓ</i> = 7 to fresh data up to 2·10<sup>10</sup> (log `check_tau3_ell7_X2e10.log`).
- **Manuscripts:** all inter-paper bibliographies now cite concept DOIs (the v2.0/v4.0 texts cited September 2026 version records); data-availability links point to this release tag.
- No file of `v2.0.1` was removed or renamed.

### Provenance & Archived Dataset Notes (`v2.0.1`)
- **Reconstructed legacy scripts:** `scripts/Paper_02/crible_unifie_p1_p7.c` and `scripts/Paper_02/pell_orbits_v2.c` are reconstructed C/OpenMP sources intended to reproduce (not re-run at full `10^11` / `10^9` scale) the `P_` and `MAT_` result lines recorded in `colab_stdout_densities.log` (`10^11`) and `colab_stdout_matrix.log` (`10^9`; both archived logs begin with a `Commands:`/`Results:` header block, and `pell_orbits_v2.c` agrees identically with `pell_orbits_v3.c`, checked up to `10^7`). Likewise, `Pell_validation.py` (`scripts/Paper_02/` and `scripts/Paper_04/`) is a re-indented reconstruction of the unindented `Pell_validation.py` from the initial commit, fixing `TN = len(set(primes) - (A | B))` (`primes` is a `list` whereas `A | B` is a `set`) and adding `argparse` CLI bounds (`--d-max`, `--max-k`, `--max-p`) while preserving the original `sympy` import lines (requires **`sympy>=1.13`** for `kronecker_symbol`), three-predictor logic, and default parameters (`D_MIN = 2`, `D_MAX = 50000`, `MAX_K = 300`, `MAX_P = 100`).
- **Partial `cartographie_pell.csv` snapshot:** In `proof_and_logs/Paper_02/` (and its duplicate in `proof_and_logs/Paper_03/`), `cartographie_pell.csv` (`16,998,400` bytes = `4,150 × 4,096` bytes) is an interrupted default `10^8` run of the `O(p)` direct-recurrence mapper `cartographie_pell.c`, truncated mid-line at `p = 14,117,111` (`14117111,L`) on a `stdio` block-buffer boundary. Downstream readers (`extract2.py`, `purity_8192.py`, `modulo.py`) filter on `etat ∈ {'OBSTRUCTION', 'LIBRE'}`, which ignores the incomplete trailing row; the complete `10^8` dataset is `cartographie_pell_opt.csv` (`fast_cartographie_pell.c`).
- **`Paper_05` archived logs vs. standalone NSW scripts:** `proof_and_logs/Paper_05/Dk_composites_10k.txt` and `proof_and_logs/Paper_05/colab_stdout_k10000.log` are archived duplicates of the `Paper_01` outputs (`CANDIDAT_PRP` and `k : PRP` formats). By contrast, `scripts/Paper_05/generateur_diviseurs.c` and `scripts/Paper_05/crible_nsw_omp.c` implement an odd-`k` NSW variant (`2D_k = H_k^2 − 3`, `k ≥ 3`) that writes `k : PREMIER_OU_PRP` / `k : COMPOSITE ...` to `Dk_composites_10k.txt` and bare PRP index lines (`3`, `5`, `7`, ...) to `stdout`.

---

## Independent Reproducibility Pipelines

**Python dependencies for auxiliary data-mining & validation scripts (`Paper_02`–`Paper_04`):** Python `>= 3.9` with **`sympy>=1.13`** (required for `kronecker_symbol` in `Pell_validation.py`), `pandas`, `numpy`, and `matplotlib` (Note: the core zero-float V2/V4 audit suite in `scripts/Audit_V2_V4/` uses only the Python standard library and `gcc`).

### 0. Special-Prime Prefactors, 10¹¹ Joint Table & Zero-Float Audit (`Tech Note 02 v4.0` & `Paper 02 v2.0`)

Reproduces in seconds:
1. Witness primes <i>p</i> ∈ {17, 41, 73, 97} (𝔽<sub><i>p</i><sup>2</sup></sub> Frobenius on 16-th roots of unity, biquadratic law (α(1 + α)/<i>p</i>) = ±1, Galois branch fusion {<i>s</i> − 1, <i>s</i>} at <i>p</i> = 41, and rejection of the false v2 condition with 8,393 / 28,458 disagreements starting at <i>p</i> = 73);
2. Direct Pell recurrence check (<i>P<sub>k</sub></i><sup>2</sup> − 2 mod <i>p</i>) vs. Sylow order detectors over all 2,761 primes 3 ≤ <i>p</i> ≤ 25,000 (`0` exceptions);
3. Zero-exception deterministic verification of exact channel conditions and the modulo-24 lock across <i>n</i> = 28,458 (χ<sub>2</sub> = χ<sub>3</sub> = 1), <i>n</i> = 28,457 (24 &lt; <i>p</i> &lt; 1.5 × 10<sup>6</sup>), <i>n</i> = 23,189 (χ<sub>2</sub> = χ<sub>5</sub> = 1), and <i>n</i> = 14,151 (triple stratum);
4. Unified multi-scale trajectory of δ̂<sub>2</sub>(<i>X</i>) up to <i>X</i> = 2.5 × 10<sup>7</sup> (π(<i>X</i>) = 1,565,927): direct estimate 0.223313 ± 0.000332 (−0.000196, −0.59 SE from GRH-conditional δ<sub>2</sub> = 0.223509), negative observed finite-sample Chebyshev shift across all examined cutoffs, and debiased estimate 0.223477 (−0.000032, −0.10 SE).

```bash
cd scripts/Audit_V2_V4/

# 1. Pure 64/128-bit integer deterministic detector & multi-scale sieve (zero float, zero <math.h>)
gcc -O3 -Wall -Wextra -Werror audit_lot4_deterministe.c -o audit_lot4_deterministe
./audit_lot4_deterministe

# 2. Exact symbolic derivations (degree-5 factorization of nu_l, lattice sums s<=300, 10^24 fixed-point tails)
python3 -I audit_lot4_symbolique.py

# 3. Cyclotomic obstruction of 2, (8,4) & (8,8) real-signature matrices, and Galois closure thresholds
python3 -I audit_lot3_galois_disjointness.py

# 4. Closed-form Q[Lambda_7, N_7] derivation & 10^11 Table 2 subgroup-parity predictions (Appendix A of Paper 02)
python3 -I audit_table2_10e11.py
```

**Expected Reference Invariants (all 4 commands exit with code `0`):**
- `audit_lot4_deterministe`: `0` disagreements across `2,761` (`p <= 25,000`), `28,458` (`chi_2=chi_3=1`), `28,457` (mod-24 lock), `23,189` (`chi_2=chi_5=1`), `14,151` (triple); at `X = 2.5e7` (`1,565,927` primes): `direct = 0.223313 ± 0.000332`, `debiased = 0.223477`.
- `audit_lot4_symbolique`: `Lambda_5 = 0.9115193`, `Lambda_7 = 0.9498184`, `N_7 = 0.9453258`, `delta_2 = 0.223509` (`0.22350871`).
- `audit_lot3_galois_disjointness`: `7/7` non-square certificates for `W_2`, `26/26` non-cube certificates for `W_3`, `kappa_O = 424/391`, `kappa_inter = 178/159`, `j_3 = 53/60`.
- `audit_table2_10e11`: `0` disagreements on `2,200` triple-split primes (`p < 200,000`), `p = 1031` `5`-Sylow witness verified, Types `3/1/0/2` predicted `(0.419938, 0.259786, 0.196910, 0.123365)` (`+0.94`, `-1.09`, `-0.32`, `+0.43 SE`).

### 1. Paper 01 & Tech Note 01: Prime Values Census (`k <= 10,000`) & Class Numbers

Executes algebraic sanity checks, NSW candidate extraction, OpenMP trial-division sieving, PARI/GP APR-CL & ECPP primality certification, and class-number growth tracking.

```bash
cd scripts/Paper_01/

# 1. Structural Sanity Checks
gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror pell_lemma.c -o pell_lemma
./pell_lemma > ../../proof_and_logs/Paper_01/stdout_pell_lemma.log

# 2. Divisor Extraction (writes to stdout) & NSW Parallel PRP Sieve (k <= 10,000)
gcc -O3 -march=native -Wall -Wextra -Werror generateur_diviseurs.c -lgmp -o generateur_diviseurs
./generateur_diviseurs 10000 > ../../proof_and_logs/Paper_01/Dk_composites_10k.txt

gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror crible_nsw_omp.c -lgmp -o crible_nsw_omp
./crible_nsw_omp 10000 100000000 > ../../proof_and_logs/Paper_01/colab_stdout_k10000.log

# Sequential fallback (for environments without OpenMP)
gcc -O3 -march=native -Wall -Wextra -Werror crible_nsw.c -lgmp -o crible_nsw
./crible_nsw 10000 100000000 > ../../proof_and_logs/Paper_01/colab_stdout_k10000_seq.log

# 3. Deterministic APR-CL & ECPP Certification (PARI/GP)
chmod +x Deploy.sh
cat ../../proof_and_logs/Paper_01/colab_stdout_k10000.log | ./Deploy.sh > ../../proof_and_logs/Paper_01/colab_stdout_certificates.log
mv Dk_ECPP_certificates.zip ../../proof_and_logs/Paper_01/ECPP_Certificates.zip

# 4. Class Number Growth in Q(sqrt(D_k))
python3 quadclassunit.py > ../../proof_and_logs/Paper_01/quadclassunit.log

# Class numbers with explicit status: [P] (bnfcertify, unconditional) or [ERH] (Bach bound; PARI >= 2.13)
gp -q certify_class_numbers.gp > ../../proof_and_logs/Paper_01/certify_class_numbers.log
```

### 2. Paper 02: Orbit Densities & `10^11` Segmented Hardware Sieve

Generates the `10^11` joint-state density matrices across `95,368` segments, includes reconstructed single-run sieves intended to reproduce (not re-run at full scale) the `MAT_` and `P_` result lines of `colab_stdout_matrix.log` (`10^9`) and `colab_stdout_densities.log` (`10^11`), maps orbital topologies via BSGS, and cross-validates the Kummer–Chebotarev analytical models.

```bash
cd scripts/Paper_02/
mkdir -p scratch

# 1. Segmented Hardware Sieve (10^11 limit, 95,368 chunks across 8 execution windows)
gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror pell_orbits_v3.c -o pell_orbits_v3
export OMP_NUM_THREADS=$(nproc)

./pell_orbits_v3 100000000000 0     20000 > ../../proof_and_logs/Paper_02/run_01.txt   # even=326937232, odd=134623929
./pell_orbits_v3 100000000000 20000 40000 > ../../proof_and_logs/Paper_02/run_02.txt   # even=307534074, odd=126631477
./pell_orbits_v3 100000000000 40000 50000 > ../../proof_and_logs/Paper_02/run_03_1.txt # even=151116919, odd=62224826
./pell_orbits_v3 100000000000 50000 60000 > ../../proof_and_logs/Paper_02/run_03_2.txt # even=149887300, odd=61717040
./pell_orbits_v3 100000000000 60000 70000 > ../../proof_and_logs/Paper_02/run_04_1.txt # even=148881780, odd=61305518
./pell_orbits_v3 100000000000 70000 80000 > ../../proof_and_logs/Paper_02/run_05_1.txt # even=148036194, odd=60950844
./pell_orbits_v3 100000000000 80000 90000 > ../../proof_and_logs/Paper_02/run_05_2.txt # even=147298359, odd=60649448
./pell_orbits_v3 100000000000 90000 95368 > ../../proof_and_logs/Paper_02/run_05_3.txt # even=78788340,  odd=32442834

python3 sum_mats.py ../../proof_and_logs/Paper_02/run_*.txt > ../../proof_and_logs/Paper_02/matrice_complete.txt

# 2. Reconstructed Matrix & Chebotarev Sieves — intended to reproduce archived MAT_ / P_ lines (not re-run at full 10^9 / 10^11 scale)
# Write to scratch/ so archived logs (which begin with a Commands:/Results: header block) are never overwritten:
gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror pell_orbits_v2.c -o pell_orbits_v2
./pell_orbits_v2 10000000 > scratch/matrix_10e7.out          # smoke test at 10^7 (agrees identically with `./pell_orbits_v3 10000000`)
# Full 10^9 comparison of MAT_ lines only:
# ./pell_orbits_v2 1000000000 > scratch/matrix_10e9.out && diff -u <(grep '^MAT_' ../../proof_and_logs/Paper_02/colab_stdout_matrix.log) scratch/matrix_10e9.out

gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror crible_unifie_p1_p7.c -o crible_unifie_p1_p7
./crible_unifie_p1_p7 10000000 > scratch/densities_10e7.out  # smoke test at 10^7
# Full 10^11 comparison of P_ lines only:
# ./crible_unifie_p1_p7 100000000000 > scratch/densities_10e11.out && diff -u <(grep '^P_' ../../proof_and_logs/Paper_02/colab_stdout_densities.log) scratch/densities_10e11.out

gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror crible_densites_10e9.c -o crible_densites_10e9
./crible_densites_10e9 10000000 > scratch/densites_p1_10e7.out  # pass 1000000000 for full 10^9 run

# 3. Orbital Cartography & Immersion Indexing
gcc -O3 -march=native -Wall -Wextra -Werror moteur_csv.c -o moteur_csv
./moteur_csv > ../../proof_and_logs/Paper_02/cartographie_pell_1M.csv

# Smoke test only for O(p) direct-recurrence baseline (writes scratch/cartographie_pell.csv; archived CSV is truncated at p = 14,117,111)
gcc -O3 -march=native -Wall -Wextra -Werror cartographie_pell.c -o scratch/cartographie_pell
(cd scratch && ./cartographie_pell 100000)

gcc -O3 -march=native -Wall -Wextra -Werror fast_cartographie_pell.c -o fast_cartographie_pell
./fast_cartographie_pell 100000000 && mv cartographie_pell_opt.csv ../../proof_and_logs/Paper_02/

gcc -O3 -march=native -Wall -Wextra -Werror analyser_grille_immersion.c -o analyser_grille_immersion
./analyser_grille_immersion && mv grille_immersion.csv ../../proof_and_logs/Paper_02/

# 4. Data Mining, Legendre Mappings & Kummer-Chebotarev Validation (link archived CSVs into CWD)
ln -sf ../../proof_and_logs/Paper_02/cartographie_pell.csv .
ln -sf ../../proof_and_logs/Paper_02/cartographie_pell_opt.csv .
ln -sf ../../proof_and_logs/Paper_02/grille_immersion.csv .

python3 croiser_kummer.py
python3 extract2.py
python3 analyse_symboles.py
python3 exclusions.py
python3 modeles_kummer_chebotarev.py
python3 Pell_validation.py              # requires sympy>=1.13; default D_MAX=50000 (add `--d-max 5000` for a quick check)
rm -f cartographie_pell.csv cartographie_pell_opt.csv grille_immersion.csv matrice_exclusion_legendre.pdf
```

### 3. Paper 03: Structural Arithmetic, Modulo-12 Coverings & Sophie Germain Pairs

Evaluates affine dualities (<i>E<sub>k</sub></i> = 2<i>D<sub>k</sub></i> + 1 for odd <i>k</i>), verifies 2-adic purity states, certifies Sophie Germain pairs via Pocklington's <i>N</i> − 1 criterion, and computes Hardy–Littlewood–Bateman–Horn constants (<i>C</i><sub>SG</sub><sup>odd</sup> ≈ 8.9 ± 0.1, <i>C</i><sub>SG</sub> = 4 <i>C</i><sub>SG</sub><sup>odd</sup> ≈ 35.5 ± 0.5).

```bash
cd scripts/Paper_03/
gcc -O3 -march=native -Wall -Wextra -Werror certificateur_pocklington.c -lgmp -o certificateur_pocklington
./certificateur_pocklington 3000 > ../../proof_and_logs/Paper_03/stdout_pocklington_k3000.log

ln -sf ../../proof_and_logs/Paper_03/cartographie_pell.csv .
python3 purity_8192.py
python3 modulo.py
python3 constantes_asymptotiques.py
rm -f cartographie_pell.csv
```

### 4. Paper 04: Universal Generalization & Fibonacci–Lucas Norm Forms

Applies the neighbor splitting criterion 𝒩(<i>d</i>) = {sf(<i>d</i><sup>2</sup> − 1), sf(<i>d</i><sup>2</sup> + 1)} across real quadratic fields, verifies Pell-fiber target exponents <i>e</i><sub>±</sub>(<i>d</i>), sharp covering-density bounds ρ<sub><i>p</i></sub> ≤ 8 / π<sub><i>P</i></sub>(<i>p</i>) (<i>d</i> &lt; 20,000), and the Fibonacci–Lucas affine coupling <i>E<sub>n</sub></i> = 5<i>D<sub>n</sub></i> + 4.

```bash
cd scripts/Paper_04/
gcc -O3 -march=native -Wall -Wextra -Werror crible_fibonacci_lucas.c -lgmp -o crible_fibonacci_lucas
./crible_fibonacci_lucas 1000

gcc -O3 -march=native -Wall -Wextra -Werror analyser_immersion.c -o analyser_immersion
./analyser_immersion && mv grille_immersion.csv ../../proof_and_logs/Paper_04/

ln -sf ../../proof_and_logs/Paper_04/cartographie_pell_opt.csv .
ln -sf ../../proof_and_logs/Paper_04/grille_immersion.csv .
python3 croiser_kummer.py
rm -f cartographie_pell_opt.csv grille_immersion.csv

python3 Pell_validation.py              # requires sympy>=1.13; default D_MAX=50000 (add `--d-max 5000` for a quick check)
python3 dynamique_orbites.py
python3 exploration_systemes_couvrants.py
```

### 5. Paper 05 & Lean 4 Formalization Verification

In `proof_and_logs/Paper_05/`, `Dk_composites_10k.txt` and `colab_stdout_k10000.log` are archived copies of the `Paper_01` outputs, whereas `scripts/Paper_05/generateur_diviseurs.c` and `scripts/Paper_05/crible_nsw_omp.c` implement a standalone odd-<i>k</i> NSW variant (2<i>D<sub>k</sub></i> = <i>H<sub>k</sub></i><sup>2</sup> − 3, <i>k</i> ≥ 3) writing `PREMIER_OU_PRP` status lines and bare PRP index lines; the smoke-test commands below write their outputs into `scratch/` so the archived `Paper_01`-format logs are preserved untouched.

```bash
cd scripts/Paper_05/
mkdir -p scratch

# Smoke test only (writes outputs into scratch/ without overwriting archived Paper_01-format logs):
gcc -O3 -march=native -Wall -Wextra -Werror generateur_diviseurs.c -lgmp -o scratch/generateur_diviseurs
(cd scratch && ./generateur_diviseurs 10000)                 # writes scratch/Dk_composites_10k.txt (`PREMIER_OU_PRP` format)

gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror crible_nsw_omp.c -lgmp -o scratch/crible_nsw_omp
./scratch/crible_nsw_omp 10000 100000000 > scratch/nsw_prp_indices_k10000.log

# ECPP certification of the 9 large odd-k primes (83 <= k <= 3663; archived log also includes the Colab apt-get preamble)
chmod +x Deploy.sh
./Deploy.sh > scratch/ecpp_9certs.log && mv Dk_ECPP_certificates.zip scratch/ECPP_Certificates.zip

# Formal machine-checked identities, modulo-12 covering, prime-divisor classes (mod 8/24/40),
# strong divisibility of P_k & Pratt primality certificates (Lean 4)
cd ../../lean/
lake build
```

#### Scope of the Lean 4 Formalization (`lean/`, CI-verified via `lake build`) vs. Manuscript Proofs
Each Lean 4 module is numbered after its canonical manuscript:
- **Mechanically verified in `lean/` (`0` `sorry`, `0` custom axioms, `0` `native_decide`):**
  - `Core.lean`: Pell fundamental identity <i>H<sub>k</sub></i><sup>2</sup> − 2<i>P<sub>k</sub></i><sup>2</sup> = (−1)<sup><i>k</i></sup>.
  - `Paper01_PellNormForms.lean` (*Paper 01*): parity of <i>D<sub>k</sub></i>, <i>D<sub>k</sub></i> ≡ 7 (mod 8) for odd <i>k</i>, 7 ∤ <i>D<sub>k</sub></i>, and (<i>P<sub>k</sub></i><sup>2</sup> − 1)<sup>2</sup> − <i>D<sub>k</sub></i> <i>P<sub>k</sub></i><sup>2</sup> = 1.
  - `Paper02_SpecialPrimesMod24.lean` (*Paper 02 & Tech Note 02*): pure modular congruence implication of `mod_24_lock` (<i>p</i> ≡ ±1 (mod 8) ∧ <i>p</i> ≡ ±1 (mod 12) ⟹ <i>p</i> ≡ ±1 (mod 24) and <i>p</i> ≡ 23 (mod 24) ⟺ (<i>p</i> − 1) mod 2 = 0 ∧ (<i>p</i> − 1) mod 4 ≠ 0 ∧ (<i>p</i> − 1) mod 3 ≠ 0) and exact rational identities (`424/391`, `178/159`, `119/124` from given rational inputs).
  - `Paper03_StructuralArithmetic.lean` (*Paper 03*): affine coupling <i>E<sub>k</sub></i> = 2<i>D<sub>k</sub></i> + (−1)<sup><i>k</i></sup> + 2, Cassini folding <i>E</i><sub>2<i>m</i>+2</sub> = <i>H</i><sub>2<i>m</i>+1</sub><i>H</i><sub>2<i>m</i>+3</sub>, BLS identity <i>E</i><sub>2<i>m</i>+1</sub> + 1 = 2<i>P</i><sub>2<i>m</i></sub><i>P</i><sub>2<i>m</i>+2</sub>, and modulo-12 covering partition 5 ∣ (<i>H<sub>k</sub></i><sup>2</sup> + 6) ∨ 7 ∣ (<i>H<sub>k</sub></i><sup>2</sup> + 6).
  - `Paper04_UniversalGeneralization.lean` (*Paper 04*): universal determinant identity <i>y<sub>k</sub></i><sup>2</sup> − <i>d</i> = <i>y</i><sub><i>k</i>−1</sub><i>y</i><sub><i>k</i>+1</sub> − (<i>d</i> − <i>y</i><sub>1</sub><sup>2</sup> <i>N</i><sup><i>k</i>−1</sup>), ring congruence core (`IsSquare` in `ZMod p`) of the neighbor splitting criterion, and Fibonacci–Lucas coupling <i>L</i><sup>2</sup> − 2 = 5(<i>F</i><sup>2</sup> − 2) + 4.
  - `Paper05_NSWReduction.lean` (*Paper 05 & Tech Note 01*): NSW algebraic identity 2<i>D</i><sub>2<i>m</i>+1</sub> = <i>H</i><sub>2<i>m</i>+1</sub><sup>2</sup> − 3.
  - `Paper02_PrimeDivisorClasses.lean` (*Paper 02 & Tech Note 02*, `v2.1.0`): every odd prime <i>p</i> ∣ <i>D<sub>k</sub></i> satisfies <i>p</i> ≡ ±1 (mod 8), hence 3, 5 ∤ <i>D<sub>k</sub></i>; neighbor criterion with explicit witness <i>H<sub>k</sub></i> (3 is a square mod <i>p</i> for odd <i>k</i>, 5 for even <i>k</i>); via quadratic reciprocity (Mathlib), **the modulo-24 lock <i>p</i> ≡ ±1 (mod 24) is derived from <i>p</i> ∣ <i>D<sub>k</sub></i> for odd <i>k</i>** (no congruence hypotheses), and <i>p</i> ≡ 1, 9, 31, 39 (mod 40) for even <i>k</i>; |<i>D<sub>k</sub></i>| prime ⟹ <i>k</i> ∈ {0, 2} or <i>k</i> odd; primality of <i>D</i><sub>3</sub>, <i>D</i><sub>5</sub>, <i>D</i><sub>7</sub>; equality of the two closed forms of ν<sub><i>ℓ</i></sub>.
  - `Paper01_PrattCertificates.lean` (*Paper 01 & Tech Note 01*, `v2.1.0`): Lucas–Pratt criterion (from Mathlib's `lucas_primality`) and kernel-checked recursive Pratt certificates proving <i>D</i><sub>27</sub>, <i>D</i><sub>31</sub>, <i>D</i><sub>39</sub>, <i>D</i><sub>83</sub> (63 digits) and <i>D</i><sub>139</sub> (106 digits) prime, i.e. every prime value with <i>k</i> ≤ 200 found by the census (certificates generated by `scripts/Lean_Pratt/pratt_certificates.gp`). Lean proves the primality of these values; that no other <i>D<sub>k</sub></i> with <i>k</i> ≤ 200 is prime comes from the sieve and is not formalized.
  - `Paper05_StrongDivisibility.lean` (*Paper 05*, `v2.1.0`): addition formula <i>P</i><sub><i>m</i>+<i>n</i>+1</sub> = <i>P</i><sub><i>m</i>+1</sub><i>P</i><sub><i>n</i>+1</sub> + <i>P<sub>m</sub></i><i>P<sub>n</sub></i>, strong divisibility gcd(<i>P<sub>m</sub></i>, <i>P<sub>n</sub></i>) = <i>P</i><sub>gcd(<i>m</i>,<i>n</i>)</sub> (Mathlib `Nat.IsStrongDvdSequence`), <i>D<sub>k</sub></i> = <i>P</i><sub><i>k</i>−1</sub><i>P</i><sub><i>k</i>+1</sub> − (2 + (−1)<sup><i>k</i></sup>), no prime divisor of <i>D<sub>k</sub></i> divides <i>P</i><sub><i>k</i>±1</sub> (so its rank of apparition in (<i>P<sub>n</sub></i>) divides neither <i>k</i> − 1 nor <i>k</i> + 1), and gcd(<i>D<sub>k</sub></i>, <i>P<sub>k</sub></i>) ∣ 2.
- **Proven in the manuscripts (`TN02` v4.0–v5.0, `P02` v2.0–v2.1) and NOT formalized in Lean 4:** finite-group Sylow order characterizations of ε mod <i>p</i>, (8, 4) and (8, 4(<i>ℓ</i> − 1)) real-signature Kummer maximality of <i>W</i><sub>2</sub> and <i>W</i><sub>3</sub>, Galois closure thresholds and subfield intersections of Gal(ℒ<sub><i>a</i>,<i>b</i></sub> / <i>B</i><sub><i>a</i>,<i>b</i></sub>), the odd-<i>ℓ</i> Kummer disjointness lemma (`TN02` v5.0, Lem. 9), and all unconditional Dirichlet–Chebotarev natural densities (`[D]`), while infinite-tail Euler products over <i>ℓ</i> ≥ 5, 7 remain conditional on GRH (`[H]`; their truncations at any finite level are unconditional, `TN02` v5.0, Cor. 3).

---

## Methodological Safeguards & Zero-Float Policy

1. **Deterministic Verification Prior to Statistics (`0` Exceptions):** Every group-theoretic channel condition, Pell-fiber exponent law, and reciprocity lock is tested deterministically against exact multiplicative-order or recurrence detectors before any frequency comparison.
2. **Zero Floating-Point Execution:** All modular arithmetic, Tonelli–Shanks square roots, 𝔽<sub><i>p</i><sup>2</sup></sub> Frobenius evaluations, and binomial standard-error trackers (`isqrt` over `unsigned __int128`) run strictly in integer arithmetic.
3. **Strict Provenance Separation:** Exact algebraic proofs (`[P]`), unconditional Dirichlet–Chebotarev densities (`[D]`), infinite-tail GRH Euler products (`[H]`), and finite-cutoff empirical frequencies (`[M]`) are never conflated; lattice sums are never reported as measurements.

---

## Citation

If you use this codebase, the primality certificates, or the Kummer–Chebotarev density models in your work, please cite the unifying survey note and the special-prime prefactors technical note:

```bibtex
@misc{moulin2026unified,
  author       = {Moulin, Samuel},
  title        = {Norm Forms of Second-Order Recurrences: A Unified Theory},
  year         = {2026},
  month        = dec,
  version      = {2.1},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.22778419},
  url          = {https://doi.org/10.5281/zenodo.22778419},
  note         = {Concept DOI (all versions)}
}

@misc{moulin2026specialprime,
  author       = {Moulin, Samuel},
  title        = {Special-Prime Corrections to the Divisor Density: Unification at odd $\ell$, $2$-maximality at $\ell=2$, Kummer-tower disjointness, and GRH-conditional assembly of $\delta_2$},
  year         = {2026},
  month        = dec,
  version      = {5.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.22776795},
  url          = {https://doi.org/10.5281/zenodo.22776795},
  note         = {Concept DOI (all versions)}
}
```

## License

Released under the [MIT License](LICENSE). © 2026 Samuel Moulin.
