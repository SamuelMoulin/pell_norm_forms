# Pell Norm Forms: Computational, Algebraic, and Analytic Arithmetic (`OEIS A395408`)

[![OEIS](https://img.shields.io/badge/OEIS-A395408-blue)](https://oeis.org/A395408)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Arithmetic](https://img.shields.io/badge/Arithmetic-100%25%20Integer%20(Zero--Float)-critical)](#methodological-safeguards--zero-float-policy)
[![Zenodo Monograph](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.22778420-blue)](https://doi.org/10.5281/zenodo.22778420)
[![CI](https://github.com/SamuelMoulin/pell_norm_forms/actions/workflows/ci.yml/badge.svg)](https://github.com/SamuelMoulin/pell_norm_forms/actions/workflows/ci.yml)

This repository contains the computational sieves, deterministic algebraic audit scripts, Lean 4 formalizations, execution logs, and primality certificates supporting the research program on the Pell norm form sequence

```math
D_k = P_k^2 - 2 = \mathrm{N}_{\mathbb{Q}(\sqrt{2})/\mathbb{Q}}(P_k + \sqrt{2}) \qquad (k \ge 1,\ \text{OEIS A395408}),
```

its half-companion dual $`E_k = H_k^2 - 2`$ ($`E_k = 2D_k + 1`$ for odd $`k`$), and its universal generalization $`D_k^{(d)} = y_k^2 - d`$ across all real quadratic fields $`\mathbb{Q}(\sqrt{d})`$.

Every numerical sieve and modular detector in this codebase is engineered for **strict integer arithmetic** (`uint64_t`, `__int128`, GMP `mpz_t`, and exact rational/symbolic verification in $`\mathbb{Z}[\ell]`$). Floating-point types (`float`, `double`) and `<math.h>` routines are excluded from all deterministic sieves and algebraic detectors to prevent precision drift.

---

## Key Results Summary (Unconditional Special-Prime Prefactors & GRH-Conditional $`\delta_2`$)

We enforce strict epistemic status labels across the entire corpus: **`[P]`** algebraically proven, **`[D]`** natural density proven unconditionally via Dirichlet–Chebotarev and finite-tail bounds, **`[H]`** infinite-product Artin–Hooley–Stephens heuristic (rigorous under GRH), and **`[M]`** empirically measured in pure integer arithmetic with binomial standard error.

| Quantity / Structural Statement | Exact Closed Form / Value | Epistemic Status | Primary Reference |
| :--- | :--- | :---: | :--- |
| Certified odd-index primes of $`D_k = P_k^2 - 2`$ ($`k \le 10\,000`$) | $`15`$ odd indices up to $`k = 3663`$ ($`2\,804`$ digits) + $`D_2 = 2`$ | **`[P]`** (APR-CL / ECPP) | Paper 01, Tech Note 01 |
| Cyclotomic obstruction of generator $`2`$ in $`\langle 2,\varepsilon,\xi,\varphi\rangle`$ | $`2 = (\zeta_8+\zeta_8^{-1})^2`$, $`2\varepsilon^2 = (\zeta_{16}+\zeta_{16}^{-1})^4`$ | **`[P]`** | **Canonical:** Tech Note 02 (v4.0, Prop. 5) |
| Abelian-subfield signature & 2-maximality of $`W_2 = \langle\varepsilon,\xi,\varphi\rangle`$ | $`[E_n(W_2^{1/2^n}) : E_n] = 2^{3n}`$ via $`(8,4)`$ real signatures | **`[P]`** | **Canonical:** Tech Note 02 (v4.0, Lem. 5, Thm. 1) |
| Unconditional 2-adic channel densities & parity coupling | $`f_2^{(E)} = \frac{19}{28}`$, $`f_2^{(O)} = \frac{17}{28}`$, $`J_1 = \frac{1}{20}`$, $`f_2^{(E\cap O)} = \frac{21}{40}`$ | **`[P]+[D]`** | **Canonical:** Tech Note 02 (v4.0, Lem. 6, Thm. 2, Prop. 8); Paper 02 (v2.0, Thm. 2.3) |
| Modulo-24 deterministic lock on $`\{\chi_2 = \chi_3 = 1\}`$ | $`p \equiv -1 \pmod{24} \iff s = 1 \iff s_3 = 0`$ ($`0/28\,457`$ exc.) | **`[P]+[D]`** | **Canonical:** Tech Note 02 (v4.0, Thm. 3); Paper 02 (v2.0, Thm. 2.1) |
| Linear disjointness of 2- and 3-adic Kummer towers | $`\mathrm{Gal}(\mathcal{L}_{a,b}/B_{a,b}) \cong (\mathbb{Z}/2^a\mathbb{Z})^3 \times \mathbb{Z}/2\mathbb{Z} \times (\mathbb{Z}/3^b\mathbb{Z})^3 \times \mathbb{Z}/3\mathbb{Z}`$ | **`[P]+[D]`** (no GRH) | **Canonical:** Tech Note 02 (v4.0, Thms. 4–5) |
| Exact cross-tower couplings, $`S_w`$, & $`10^{11}`$ joint table | $`\kappa_O = \frac{424}{391}`$, $`\kappa_\cap = \frac{178}{159}`$, $`j_3 = \frac{53}{60}`$, $`j_5 = \frac{47}{52}`$, $`S_w = \frac{1463}{1612}\Lambda_7`$ | **`[P]+[D]`** ($`\times`$ **`[H]`** tail) | **Canonical:** Tech Note 02 (v4.0, Cors. 1–2); Paper 02 (v2.0, §3, App. A) |
| Generic joint factor ($`\ell \ge 7`$) & unified odd $`\ell`$ correction | $`\nu_\ell = 1 - \frac{\ell}{(\ell-1)(\ell^2+1)}`$, $`\mu_\ell = 1 - \frac{c_\ell \ell^{1-2a}}{\ell^3-1}`$ | **`[P]`** formula / **`[H]`** tail | **Canonical:** Tech Note 02 (v4.0, Props. 1, 9); Paper 04 (v2.0, §5) |
| GRH-conditional global divisor density $`\delta_2`$ of $`D_k = P_k^2 - 2`$ | $`\delta_2 = 0.223509`$ (at $`2.5\cdot 10^7`$: direct $`0.223313`$, $`-0.59\text{ SE}`$; debiased $`0.223477`$, $`-0.10\text{ SE}`$) | **`[P]+[D]`** $`\times`$ **`[H]`** (GRH) + **`[M]`** | Tech Note 02 (v4.0, §6) |
| Modulo-12 covering partition of $`H_k^2 + 6`$ | $`\{5, 7\}`$ partitions $`\mathbb{Z}/12\mathbb{Z}`$ ($`3`$ overlaps $`k \equiv 2 \pmod 4`$) | **`[P]`** (finite identity in Lean 4) | Paper 03 (v2.0, Thm. 3.2) |
| Sophie Germain pairs $`(D_k, E_k) = (P_k^2-2, H_k^2-2)`$ | Exactly $`2`$ pairs $`(23,47)`$ ($`k=3`$) and $`(28\,559, 57\,119)`$ ($`k=7`$) in $`k \le 10\,000`$ | **`[P]+[M]`** ($`k \le 10\,000`$) / Conjecture (BH) | Paper 03 (v2.0, §7) |

---

## Publications & Technical Notes (Zenodo DOIs)

This corpus is maintained as a **versioned living research repository on Zenodo** (preprints and technical notes evolving through tracked versions rather than journal-submitted snapshots). To prevent cross-version drift, each theorem has a **single canonical owner** listed in the Key Results Registry above (and Table 1 of Paper 05 v2.0), and all inter-paper citations specify the exact Zenodo version (`v1.0`, `v2.0`, `v4.0`):

### Core Preprint Series & Monograph
1. **Paper 01 (v1.0)** — *Norm Forms of Pell Numbers: The Sequence* $`P_k^2 - 2`$ | [`10.5281/zenodo.20271558`](https://doi.org/10.5281/zenodo.20271558)
2. **Paper 02 (v2.0)** — *Orbit Densities of the Pell Norm Form* $`P_k^2 - 2`$ *— Unconditional Special-Prime Prefactors and* $`10^{11}`$ *Sieve Validation* | [`10.5281/zenodo.22774904`](https://doi.org/10.5281/zenodo.22774904)
3. **Paper 03 (v2.0)** — *Structural Arithmetic of the Pell Norm Forms: Dualities, Covering Systems, and Sophie Germain Finiteness* | [`10.5281/zenodo.22775736`](https://doi.org/10.5281/zenodo.22775736)
4. **Paper 04 (v2.0)** — *Universal Generalization of Norm Forms over Real Quadratic Fields: Algebraic Factorization, Neighbor Splitting, and Cyclotomic Entanglement* | [`10.5281/zenodo.22776239`](https://doi.org/10.5281/zenodo.22776239)
5. **Paper 05 (v2.0, Monograph)** — *Norm Forms of Second-Order Recurrences: A Unified Theory* | [`10.5281/zenodo.22778420`](https://doi.org/10.5281/zenodo.22778420)

### Companion Technical Notes
1. **Tech Note 01 (v2.0)** — *A Computational Census of Prime Values of the Pell Norm Form* $`P_k^2 - 2`$ *— NSW Reduction and Certified Primality to* $`k = 10\,000`$ (`OEIS A395408`) | [`10.5281/zenodo.22776431`](https://doi.org/10.5281/zenodo.22776431)
2. **Tech Note 02 (v4.0)** — *Special-Prime Corrections to the Divisor Density: Unification at odd* $`\ell`$, *2-maximality at* $`\ell = 2`$, *Kummer-tower disjointness, and GRH-conditional assembly of* $`\delta_2`$ | [`10.5281/zenodo.22776796`](https://doi.org/10.5281/zenodo.22776796)

---

## Repository Architecture

To guarantee independent verification, executable scripts, deterministic V2/V4 audit suites, formal Lean 4 proofs, and immutable output logs are compartmentalized by paper:

```text
pell_norm_forms/
├── .github/workflows/ci.yml              # Automated CI: zero-float C/Python audits + Lean 4 `lake build`
├── scripts/
│   ├── Audit_V2_V4/                      # Special-Prime Prefactors & Zero-Float Audit Suite (Tech Note 02 v4.0 / Paper 02 v2.0)
│   │   ├── audit_lot4_deterministe.c     # Pure 64/128-bit integer Sylow & witness audit (zero float, up to X = 2.5e7)
│   │   ├── audit_lot4_symbolique.py      # Exact Z[l] factorization of nu_l, lattice sums, 10^24 fixed-point Euler tails
│   │   ├── audit_lot3_galois_disjointness.py # Exact cyclotomic dependencies, (8,4)/(8,8) signatures & witness certificates
│   │   └── audit_table2_10e11.py         # Closed-form Q[Lambda_7, N_7] predictions & verification for Table 2 (10^11; [H] odd-order parity)
│   ├── Paper_01/                         # Prime Values Census & Class Numbers
│   │   ├── generateur_diviseurs.c
│   │   ├── crible_nsw.c
│   │   ├── crible_nsw_omp.c
│   │   ├── generateur_certificats.gp
│   │   ├── Deploy.sh
│   │   ├── quadclassunit.py
│   │   └── pell_lemma.c
│   ├── Paper_02/                         # Orbit Densities & 10^11 Hardware Sieve
│   │   ├── pell_orbits_v3.c
│   │   ├── crible_densites_10e9.c
│   │   ├── sum_mats.py
│   │   ├── pell_validation.py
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
│   ├── Paper_03/                         # Structural Arithmetic & Sophie Germain Finiteness
│   │   ├── certificateur_pocklington.c
│   │   ├── purity_8192.py
│   │   ├── modulo.py
│   │   ├── constantes_asymptotiques.py
│   │   └── pell_lemma.c
│   ├── Paper_04/                         # Universal Generalization & Neighbor Theorem
│   │   ├── crible_fibonacci_lucas.c
│   │   ├── pell_validation.py
│   │   ├── analyser_grille_immersion.c
│   │   ├── croiser_kummer.py
│   │   ├── dynamique_orbites.py
│   │   ├── exploration_systemes_couvrants.py
│   │   └── pell_lemma.c
│   └── Paper_05/                         # Monograph Capstone Pipeline
│       ├── generateur_diviseurs.c
│       ├── crible_nsw_omp.c
│       ├── generateur_certificats.gp
│       └── Deploy.sh
├── lean/                                 # Formal Machine-Checked Proofs (Lean 4)
│   ├── PellNormForms.lean
│   └── PellNormForms/
│       ├── Core.lean
│       ├── Paper1_PellNormForms.lean
│       ├── Paper2_StructuralArithmetic.lean
│       ├── Paper3_UniversalGeneralization.lean
│       ├── Paper4_SpecialPrimesMod24.lean
│       └── Paper5_NSWReduction.lean
├── proof_and_logs/                       # Immutable Data, Certificates & Execution Logs (Read-Only)
│   ├── Paper_01/
│   │   ├── Dk_composites_10k.txt         # Divisor extraction candidates list
│   │   ├── colab_stdout_k10000.log       # NSW sieve execution log (k <= 10,000)
│   │   ├── colab_stdout_certificates.log # APR-CL & ECPP certification tracker
│   │   ├── ECPP_Certificates.zip         # Complete PARI/GP ECPP certificates up to k = 3663 (2,804 digits; Git LFS + Zenodo)
│   │   └── quadclassunit.log             # Class number growth log for Q(sqrt(D_k))
│   ├── Paper_02/
│   │   ├── Details.txt                   # Manifest of 95,368 segments and paths up to 10^11
│   │   ├── matrice_complete.txt          # Aggregated 10^11 joint-state density matrix (N = 514,742,484)
│   │   ├── colab_stdout_densities.log    # Chebotarev extraction log
│   │   ├── colab_stdout_matrix.log       # Channel configuration counts (Types 0–3)
│   │   ├── cartographie_pell_1M.csv      # Baseline orbital dataset
│   │   ├── cartographie_pell.csv         # GMP orbital mapping data
│   │   ├── cartographie_pell_opt.csv     # High-throughput BSGS dataset
│   │   └── grille_immersion.csv          # Tonelli–Shanks immersion states
│   ├── Paper_03/
│   │   ├── stdout_pocklington_k3000.log  # Sophie Germain Pocklington N-1 logs
│   │   ├── cartographie_pell.csv
│   │   └── cartographie_pell_opt.csv
│   ├── Paper_04/
│   │   ├── grille_immersion.csv
│   │   └── cartographie_pell_opt.csv
│   └── Paper_05/
│       ├── Dk_composites_10k.txt
│       ├── colab_stdout_k10000.log
│       ├── colab_stdout_certificates.log
│       └── ECPP_Certificates.zip
├── LICENSE
└── README.md
```

---

## Independent Reproducibility Pipelines

### 0. Special-Prime Prefactors, $`10^{11}`$ Joint Table & Zero-Float Audit (`Tech Note 02 v4.0` & `Paper 02 v2.0`)

Reproduces in seconds:
1. Witness primes $`p \in \{17, 41, 73, 97\}`$ ($`\mathbb{F}_{p^2}`$ Frobenius on 16-th roots of unity, biquadratic law $`(\alpha(1+\alpha)/p) = \pm 1`$, Galois branch fusion $`\{s-1,s\}`$ at $`p=41`$, and rejection of the false v2 condition with $`8\,393/28\,458`$ disagreements starting at $`p=73`$);
2. Direct Pell recurrence check ($`P_k^2 - 2 \bmod p`$) vs. Sylow order detectors over all $`2\,761`$ primes $`3 \le p \le 25\,000`$ (`0` exceptions);
3. Zero-exception deterministic verification of exact channel conditions and the modulo-24 lock across $`n = 28\,458`$ ($`\chi_2=\chi_3=1`$), $`n = 28\,457`$ ($`24 < p < 1.5\cdot 10^6`$), $`n = 23\,189`$ ($`\chi_2=\chi_5=1`$), and $`n = 14\,151`$ (triple stratum);
4. Unified multi-scale trajectory of $`\widehat{\delta}_2(X)`$ up to $`X = 2.5 \times 10^7`$ ($`\pi(X) = 1\,565\,927`$): direct estimate $`0.223313 \pm 0.000332`$ ($`-0.000196`$, $`-0.59\text{ SE}`$ from GRH-conditional $`\delta_2 = 0.223509`$), negative observed finite-sample Chebyshev shift across all examined cutoffs, and debiased estimate $`0.223477`$ ($`-0.000032`$, $`-0.10\text{ SE}`$).

```bash
cd scripts/Audit_V2_V4/

# 1. Pure 64/128-bit integer deterministic detector & multi-scale sieve (zero float, zero <math.h>)
gcc -O3 -Wall -Wextra -Werror audit_lot4_deterministe.c -o audit_lot4_deterministe
./audit_lot4_deterministe

# 2. Exact symbolic derivations (degree-5 factorization of nu_l, lattice sums s<=300, 10^24 fixed-point tails)
python3 audit_lot4_symbolique.py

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
gcc -O3 -march=native -Wall -Wextra -Werror pell_lemma.c -o pell_lemma
./pell_lemma > ../../proof_and_logs/Paper_01/stdout_pell_lemma.log

# 2. Divisor Extraction & NSW Parallel PRP Sieve (k <= 10,000)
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
```

### 2. Paper 02: Orbit Densities & `10^11` Segmented Hardware Sieve

Generates the `10^11` joint-state density matrices across `95,368` segments, maps orbital topologies via BSGS, and cross-validates the Kummer–Chebotarev analytical models.

```bash
cd scripts/Paper_02/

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

# Aggregate all segment matrices (N = 514,742,484 triple-split primes)
python3 sum_mats.py ../../proof_and_logs/Paper_02/run_*.txt > ../../proof_and_logs/Paper_02/matrice_complete.txt

# 2. Fast Local Sieve (10^9 scale verification)
gcc -O3 -march=native -Wall -Wextra -Werror crible_densites_10e9.c -o crible_densites_10e9
./crible_densites_10e9 > ../../proof_and_logs/Paper_02/colab_stdout_densities.log

# 3. Orbital Cartography & Immersion Indexing
gcc -O3 -march=native -Wall -Wextra -Werror fast_cartographie_pell.c -o fast_cartographie_pell
./fast_cartographie_pell 100000000 > ../../proof_and_logs/Paper_02/cartographie_pell_opt.csv

gcc -O3 -march=native -Wall -Wextra -Werror analyser_grille_immersion.c -o analyser_grille_immersion
./analyser_grille_immersion && mv grille_immersion.csv ../../proof_and_logs/Paper_02/
python3 croiser_kummer.py

# 4. Data Mining, Legendre Mappings & Kummer-Chebotarev Validation
gcc -O3 -march=native -Wall -Wextra -Werror moteur_csv.c -o moteur_csv
./moteur_csv ../../proof_and_logs/Paper_02/cartographie_pell_opt.csv
python3 extract2.py
python3 analyse_symboles.py
python3 exclusions.py
python3 modeles_kummer_chebotarev.py
python3 pell_validation.py
```

### 3. Paper 03: Structural Arithmetic, Modulo-12 Coverings & Sophie Germain Pairs

Evaluates affine dualities ($`E_k = 2D_k + 1`$ for odd $`k`$), verifies 2-adic purity states, certifies Sophie Germain pairs via Pocklington's $`N-1`$ criterion, and computes Hardy–Littlewood–Bateman–Horn constants ($`C_{SG}^{\mathrm{odd}} \approx 8.9 \pm 0.1`$, $`C_{SG} = 4\,C_{SG}^{\mathrm{odd}} \approx 35.5 \pm 0.5`$).

```bash
cd scripts/Paper_03/
gcc -O3 -march=native -Wall -Wextra -Werror certificateur_pocklington.c -lgmp -o certificateur_pocklington
./certificateur_pocklington 3000 > ../../proof_and_logs/Paper_03/stdout_pocklington_k3000.log

python3 purity_8192.py
python3 modulo.py
python3 constantes_asymptotiques.py
```

### 4. Paper 04: Universal Generalization & Fibonacci–Lucas Norm Forms

Applies the neighbor splitting criterion $`\mathcal{N}(d) = \{\mathrm{sf}(d^2-1), \mathrm{sf}(d^2+1)\}`$ across real quadratic fields, verifies Pell-fiber target exponents $`e_\pm(d)`$, sharp covering-density bounds $`\rho_p \le 8/\pi_P(p)`$ ($`d < 20\,000`$), and the Fibonacci–Lucas affine coupling $`E_n = 5D_n + 4`$.

```bash
cd scripts/Paper_04/
gcc -O3 -march=native -Wall -Wextra -Werror crible_fibonacci_lucas.c -lgmp -o crible_fibonacci_lucas
./crible_fibonacci_lucas 1000

python3 pell_validation.py
python3 dynamique_orbites.py
python3 exploration_systemes_couvrants.py
```

### 5. Paper 05 & Lean 4 Formalization Verification

```bash
# Capstone pipeline (Paper 05)
cd scripts/Paper_05/
gcc -O3 -march=native -Wall -Wextra -Werror generateur_diviseurs.c -lgmp -o generateur_diviseurs
./generateur_diviseurs 10000 > ../../proof_and_logs/Paper_05/Dk_composites_10k.txt
gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror crible_nsw_omp.c -lgmp -o crible_nsw_omp
./crible_nsw_omp 10000 100000000 > ../../proof_and_logs/Paper_05/colab_stdout_k10000.log

# Formal machine-checked algebraic identities, modulo-12 covering partition & modulo-24 lock (Lean 4)
cd ../../lean/
lake build
```

#### Scope of the Lean 4 Formalization (`lean/`, CI-verified via `lake build`) vs. Manuscript Proofs
To keep machine-checked statements strictly separated from paper-only Galois, Sylow-order, and Chebotarev proofs:
- **Mechanically verified in `lean/` (`0` `sorry`, `0` custom axioms, `0` `native_decide`):**
  - `Core.lean`: Pell fundamental identity $`H_k^2 - 2P_k^2 = (-1)^k`$.
  - `Paper1_PellNormForms.lean`: parity of $`D_k`$, $`D_k \equiv 7 \pmod 8`$ for odd $`k`$, $`7 \nmid D_k`$, and $`(P_k^2-1)^2 - D_k P_k^2 = 1`$.
  - `Paper2_StructuralArithmetic.lean`: affine coupling $`E_k = 2D_k + (-1)^k + 2`$, Cassini folding $`E_{2m+2} = H_{2m+1}H_{2m+3}`$, BLS identity $`E_{2m+1}+1 = 2P_{2m}P_{2m+2}`$, and modulo-12 covering partition $`5 \mid (H_k^2+6) \lor 7 \mid (H_k^2+6)`$.
  - `Paper3_UniversalGeneralization.lean`: universal determinant identity $`y_k^2 - d = y_{k-1}y_{k+1} - (d - y_1^2 N^{k-1})`$, ring congruence core (`IsSquare` in `ZMod p`) of the neighbor splitting criterion, and Fibonacci–Lucas coupling $`L^2-2 = 5(F^2-2)+4`$.
  - `Paper4_SpecialPrimesMod24.lean`: pure modular congruence implication of `mod_24_lock` ($`p \equiv \pm 1 \pmod 8 \land p \equiv \pm 1 \pmod{12} \implies p \equiv \pm 1 \pmod{24}`$ and $`p \equiv 23 \pmod{24} \iff (p-1)\bmod 2 = 0 \land (p-1)\bmod 4 \neq 0 \land (p-1)\bmod 3 \neq 0`$) and exact rational identities (`424/391`, `178/159`, `119/124` from given rational inputs).
  - `Paper5_NSWReduction.lean`: NSW algebraic identity $`2D_{2m+1} = H_{2m+1}^2 - 3`$.
- **Proven in the manuscripts (`TN02` v4.0, `P02` v2.0) and NOT formalized in Lean 4:** quadratic reciprocity $`(2/p)=(3/p)=1 \implies p\equiv\pm 1\pmod{24}`$, finite-group Sylow order characterizations of $`\varepsilon \bmod p`$, $`(8,4)`$ and $`(8,4(\ell-1))`$ real-signature Kummer maximality of $`W_2`$ and $`W_3`$, Galois closure thresholds and subfield intersections of $`\mathrm{Gal}(\mathcal{L}_{a,b}/B_{a,b})`$, and all unconditional Dirichlet–Chebotarev natural densities (`[D]`), while infinite-tail Euler products over $`\ell \ge 5, 7`$ remain conditional on GRH (`[H]`).

---

## Methodological Safeguards & Zero-Float Policy

1. **Deterministic Verification Prior to Statistics (`0` Exceptions):** Every group-theoretic channel condition, Pell-fiber exponent law, and reciprocity lock is tested deterministically against exact multiplicative-order or recurrence detectors before any frequency comparison.
2. **Zero Floating-Point Execution:** All modular arithmetic, Tonelli–Shanks square roots, $`\mathbb{F}_{p^2}`$ Frobenius evaluations, and binomial standard-error trackers (`isqrt` over `unsigned __int128`) run strictly in integer arithmetic.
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
  version      = {2.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.22778420},
  url          = {https://doi.org/10.5281/zenodo.22778420}
}

@misc{moulin2026specialprime,
  author       = {Moulin, Samuel},
  title        = {Special-Prime Corrections to the Divisor Density: Unification at odd $\ell$, $2$-maximality at $\ell=2$, Kummer-tower disjointness, and GRH-conditional assembly of $\delta_2$},
  year         = {2026},
  month        = dec,
  version      = {4.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.22776796},
  url          = {https://doi.org/10.5281/zenodo.22776796}
}
```

## License

Released under the [MIT License](LICENSE). © 2026 Samuel Moulin.
