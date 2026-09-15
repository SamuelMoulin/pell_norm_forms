# Pell Norm Forms: Computational and Structural Arithmetic

This repository contains the numerical execution pipelines used to explore, sieve, and certify the Pell norm form sequence P_k^2 - 2 (OEIS A395408). 

The codebase is engineered for strict exact integer arithmetic. Floating-point operations are completely excluded from the execution scripts to prevent precision drift. The pipeline leverages OpenMP-accelerated C routines for trial division and modular indexing, coupled with independent scripts for deterministic primality verification via APR-CL and ECPP.

## 🗂️ Repository Architecture

To guarantee absolute independent verification, both executable scripts and corresponding output logs are strictly compartmentalized by academic paper. Each subdirectory operates as an isolated execution environment.

    pell_norm_forms/
    ├── scripts/
    │   ├── Paper_01/                         # Prime Values Census
    │   │   ├── generateur_diviseurs.c
    │   │   ├── crible_nsw.c
    │   │   ├── crible_nsw_omp.c
    │   │   ├── generateur_certificats.gp
    │   │   ├── Deploy.sh
    │   │   ├── quadclassunit.py
    │   │   └── pell_lemma.c
    │   ├── Paper_02/                         # Orbit Densities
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
    │   ├── Paper_03/                         # Structural Arithmetic
    │   │   ├── certificateur_pocklington.c
    │   │   ├── purity_8192.py
    │   │   ├── modulo.py
    │   │   ├── constantes_asymptotiques.py
    │   │   └── pell_lemma.c
    │   ├── Paper_04/                         # Universal Generalization
    │   │   ├── crible_fibonacci_lucas.c
    │   │   ├── pell_validation.py
    │   │   ├── analyser_grille_immersion.c
    │   │   ├── croiser_kummer.py
    │   │   ├── dynamique_orbites.py
    │   │   ├── exploration_systemes_couvrants.py
    │   │   └── pell_lemma.c
    │   └── Paper_05/                         # Monograph Synthesis
    │       ├── generateur_diviseurs.c
    │       ├── crible_nsw_omp.c
    │       ├── generateur_certificats.gp
    │       └── Deploy.sh
    ├── proofs_and_logs/                      # Immutable Data & Execution Proofs (Read-Only)
    │   ├── Paper_01/
    │   │   ├── Dk_composites_10k.txt         # Divisor extraction candidates list
    │   │   ├── colab_stdout_k10000.log       # Sieve execution log
    │   │   ├── colab_stdout_certificates.log # Certification routine tracker
    │   │   ├── Dk_ECPP_certificates.zip      # Unconditional certificates package
    │   │   └── quadclassunit.log             # h_k class number growth logs
    │   ├── Paper_02/
    │   │   ├── Details.txt                   # Manifest of segments and paths
    │   │   ├── matrice_complete.txt          # Aggregated 10^11 density matrix
    │   │   ├── colab_stdout_densities.log    # Chebotarev extraction terminal log
    │   │   ├── colab_stdout_matrix.log       # Topological configuration counts
    │   │   ├── cartographie_pell_1M.csv      # Early baseline data
    │   │   ├── cartographie_pell.csv         # GMP mapping data
    │   │   ├── cartographie_pell_opt.csv     # Optimized massive BSGS dataset
    │   │   └── grille_immersion.csv          # Tonelli-Shanks immersion states
    │   ├── Paper_03/
    │   │   ├── stdout_pocklington_k3000.log  # Sophie Germain Pocklington certificates
    │   │   ├── cartographie_pell.csv         # Duplicated for standalone modulo check
    │   │   └── cartographie_pell_opt.csv     # Duplicated for standalone purity mining
    │   ├── Paper_04/
    │   │   ├── grille_immersion.csv          # Duplicated for structural cross-validation
    │   │   └── cartographie_pell_opt.csv     # Duplicated for structural cross-validation
    │   └── Paper_05/
    │       ├── Dk_composites_10k.txt         # Duplicated for final capstone audit
    │       ├── colab_stdout_k10000.log       # Duplicated for final capstone audit
    │       ├── colab_stdout_certificates.log # Duplicated for final capstone audit
    │       └── Dk_ECPP_certificates.zip      # Duplicated for final capstone audit
    └── README.md

## 📄 Publications & Documents

All final documents and technical notes are hosted, versioned, and assigned DOIs on Zenodo:

1. **Norm Forms of Pell Numbers: The Sequence P_k^2 - 2** | https://zenodo.org/records/20271558
2. **Empirical Observations and Heuristic Modeling of the Orbit Densities of the Pell Sequence Modulo Primes** | https://zenodo.org/records/22774904
3. **Structural Arithmetic of the Pell Norm Forms: Dualities, Covering Systems, and Sophie Germain Finiteness** | https://zenodo.org/records/22775736
4. **Universal Generalization of Norm Forms over Real Quadratic Fields** | https://zenodo.org/records/22776239
5. **Norm Forms of Second-Order Recurrences: A Unified Theory** | https://zenodo.org/records/22778420

## 📝 Technical Notes

Complementary technical notes providing foundational computational censuses, explicit $l=2$ conditions, and modulo 24 lock proofs are archived on Zenodo:

1. *A Computational Census of Prime Values of the Pell Norm Form $P_k^2-2$: NSW Reduction and Certified Primality to $k=10\,000$* (OEIS A395408) | https://zenodo.org/records/22776431
2. *Special-Prime Corrections to the Divisor Density: Exact $l=2$ Conditions, the Modulo 24 Lock, and Kummer-Tower Disjointness* | https://zenodo.org/records/22776796

## ⚙️ Independent Reproducibility Pipelines

This section documents the execution commands required to reproduce the specific claims of each individual paper using the isolated environment blocks.

### Paper 01: Prime Values Census & Class Numbers
Executes foundational algebraic sanity checks, extracts candidates, certifies them via ECPP, and computes class number exponential growth.

    cd scripts/Paper_01/
    
    # 1. Structural Sanity Checks
    gcc -O3 -march=native -Wall -Wextra -Werror pell_lemma.c -o pell_lemma
    ./pell_lemma > ../../proofs_and_logs/Paper_01/stdout_pell_lemma.log
    
    # 2. Divisor Extraction & PRP Sieve
    apt-get install libgmp-dev
    gcc -O3 -march=native -Wall -Wextra -Werror generateur_diviseurs.c -lgmp -o generateur_diviseurs
    ./generateur_diviseurs 10000 > ../../proofs_and_logs/Paper_01/Dk_composites_10k.txt
    
    # Primary parallel execution
    gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror crible_nsw_omp.c -lgmp -o crible_nsw_omp
    ./crible_nsw_omp 10000 100000000 > ../../proofs_and_logs/Paper_01/colab_stdout_k10000.log
        
    # Sequential baseline (Alternative for environments without OpenMP)
    gcc -O3 -march=native -Wall -Wextra -Werror crible_nsw.c -lgmp -o crible_nsw
    ./crible_nsw 10000 100000000 > ../../proofs_and_logs/Paper_01/colab_stdout_k10000_seq.log

    # 3. ECPP Certification
    apt-get install pari-gp zip
    chmod +x Deploy.sh
    cat ../../proofs_and_logs/Paper_01/colab_stdout_k10000.log | ./Deploy.sh > ../../proofs_and_logs/Paper_01/colab_stdout_certificates.log
    mv Dk_ECPP_certificates.zip ../../proofs_and_logs/Paper_01/

    # 4. Class Number Growth
    python quadclassunit.py > ../../proofs_and_logs/Paper_01/quadclassunit.log

### Paper 02: Orbit Densities & Kummer Theory
Generates hardware density matrices, maps orbital topologies via BSGS, and validates the Kummer-Chebotarev analytical models.

    cd scripts/Paper_02/
    
    # 1. Massive Hardware Sieve (10^11 limit, 95,368 total chunks)
    gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror pell_orbits_v3.c -o pell_orbits_v3

    * RUN 1 (18h):
        export OMP_NUM_THREADS=$(nproc) && ./pell_orbits_v3 100000000000 0 20000 > ../../proofs_and_logs/Paper_02/run_01.txt
        *(SEG_WINDOW start=0 end=20000. PATHS: even=326937232, odd=134623929)*
    * RUN 2 (10h):
        export OMP_NUM_THREADS=$(nproc) && ./pell_orbits_v3 100000000000 20000 40000 > ../../proofs_and_logs/Paper_02/run_02.txt
        *(SEG_WINDOW start=20000 end=40000. PATHS: even=307534074, odd=126631477)*
    * RUN 3_1 (15h):
        export OMP_NUM_THREADS=$(nproc) && ./pell_orbits_v3 100000000000 40000 50000 > ../../proofs_and_logs/Paper_02/run_03_1.txt
        *(SEG_WINDOW start=40000 end=50000. PATHS: even=151116919, odd=62224826)*
    * RUN 3_2 (15h):
        export OMP_NUM_THREADS=$(nproc) && ./pell_orbits_v3 100000000000 50000 60000 > ../../proofs_and_logs/Paper_02/run_03_2.txt
        *(SEG_WINDOW start=50000 end=60000. PATHS: even=149887300, odd=61717040)*
    * RUN 4_1 (14h):
        export OMP_NUM_THREADS=$(nproc) && ./pell_orbits_v3 100000000000 60000 70000 > ../../proofs_and_logs/Paper_02/run_04_1.txt
        *(SEG_WINDOW start=60000 end=70000. PATHS: even=148881780, odd=61305518)*
    * RUN 5_1:
        export OMP_NUM_THREADS=$(nproc) && ./pell_orbits_v3 100000000000 70000 80000 > ../../proofs_and_logs/Paper_02/run_05_1.txt
        *(SEG_WINDOW start=70000 end=80000. PATHS: even=148036194, odd=60950844)*
    * RUN 5_2:
        export OMP_NUM_THREADS=$(nproc) && ./pell_orbits_v3 100000000000 80000 90000 > ../../proofs_and_logs/Paper_02/run_05_2.txt
        *(SEG_WINDOW start=80000 end=90000. PATHS: even=147298359, odd=60649448)*
    * RUN 5_3:
        export OMP_NUM_THREADS=$(nproc) && ./pell_orbits_v3 100000000000 90000 95368 > ../../proofs_and_logs/Paper_02/run_05_3.txt
        *(SEG_WINDOW start=90000 end=95368. PATHS: even=78788340, odd=32442834)*

    * Assembly:
        python sum_mats.py ../../proofs_and_logs/Paper_02/run_*.txt > ../../proofs_and_logs/Paper_02/matrice_complete.txt

    # 2. Fast Local Sieve (10^9 scale verification)
    gcc -O3 -march=native -Wall -Wextra -Werror crible_densites_10e9.c -o crible_densites_10e9
    ./crible_densites_10e9 > ../../proofs_and_logs/Paper_02/colab_stdout_densities.log
    
    # 3. Orbital Cartography
    gcc -O3 -march=native -Wall -Wextra -Werror fast_cartographie_pell.c -o fast_cartographie_pell
    ./fast_cartographie_pell 100000000 > ../../proofs_and_logs/Paper_02/cartographie_pell_opt.csv
    
    # 4. Modular Immersion Indexing
    gcc -O3 -march=native -Wall -Wextra -Werror analyser_grille_immersion.c -o analyser_grille_immersion
    ./analyser_grille_immersion
    mv grille_immersion.csv ../../proofs_and_logs/Paper_02/
    python croiser_kummer.py
    
    # 5. Data Mining & Legendre Mappings
    gcc -O3 -march=native -Wall -Wextra -Werror moteur_csv.c -o moteur_csv
    ./moteur_csv ../../proofs_and_logs/Paper_02/cartographie_pell_opt.csv
    python extract2.py
    python analyse_symboles.py
    python exclusions.py
    
    # 6. Theoretical Derivation & Validation
    python modeles_kummer_chebotarev.py
    python pell_validation.py

### Paper 03: Structural Arithmetic & Sophie Germain
Evaluates affine dualities, validates 2-adic purity states, certifies Sophie Germain pairs using Pocklington's N-1 criterion, and derives Bateman-Horn constants.

    cd scripts/Paper_03/
    gcc -O3 -march=native -Wall -Wextra -Werror certificateur_pocklington.c -lgmp -o certificateur_pocklington
    ./certificateur_pocklington 3000 > ../../proofs_and_logs/Paper_03/stdout_pocklington_k3000.log

    python purity_8192.py
    python modulo.py
    python constantes_asymptotiques.py

### Paper 04: Universal Generalization
Applies the Neighbor Theorem across quadratic fields and runs the generalized Fibonacci-Lucas sieve.

    cd scripts/Paper_04/
    gcc -O3 -march=native -Wall -Wextra -Werror crible_fibonacci_lucas.c -lgmp -o crible_fibonacci_lucas
    ./crible_fibonacci_lucas 500

    python pell_validation.py
    python dynamique_orbites.py
    python exploration_systemes_couvrants.py

### Paper 05: Monograph Synthesis
The capstone audit re-evaluates candidate extractions and packages the verified master datasets.

    cd scripts/Paper_05/
    gcc -O3 -march=native -Wall -Wextra -Werror generateur_diviseurs.c -lgmp -o generateur_diviseurs
    ./generateur_diviseurs 10000 > ../../proofs_and_logs/Paper_05/Dk_composites_10k.txt

    gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror crible_nsw_omp.c -lgmp -o crible_nsw_omp
    ./crible_nsw_omp 10000 100000000 > ../../proofs_and_logs/Paper_05/colab_stdout_k10000.log

    chmod +x Deploy.sh
    ./Deploy.sh > ../../proofs_and_logs/Paper_05/colab_stdout_certificates.log
    mv Dk_ECPP_certificates.zip ../../proofs_and_logs/Paper_05/

## 🔗 Data Availability

All computational sieves, high-performance C parsing engines, modular state cartographies, and ECPP/Pocklington certificates are strictly hosted and maintained within the local directory structure of this repository to ensure infrastructure compliance and absolute reproducibility.
