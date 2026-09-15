#!/usr/bin/env python3
"""
quadclassunit.py – Paper 01

Validates class number growth for Pell norm primes D_k = P_k^2 - 2.
Computes regulator exactly, attempts class number via PARI/GP (with GRH),
and prints results to stdout.

Usage:
    python quadclassunit.py > quadclassunit.log
"""

import subprocess
import sys
import shutil

# Check for PARI/GP
if shutil.which("gp") is None:
    print("PARI/GP not found. Install it first:  apt-get install pari-gp", file=sys.stderr)
    sys.exit(1)

# GP script template
gp_script = r"""
default(realprecision, 80);

/* Pell numbers via fast exponentiation of the transition matrix */
P(k) = { my(M = [2, 1; 1, 0]^k); M[2,1] }

D(k) = P(k)^2 - 2;

analyse_quad(k, digit_threshold = 40) = {
    my(d, pk, Rexact, df, nd, v, h, L);
    d = D(k);
    pk = P(k);

    print("k = ", k);
    print("D = ", d);

    if(!ispseudoprime(d),
        print("NOT_PRIME: D(k) is not a probable prime.");
        return;
    );

    /* Exact regulator: fundamental unit (P_k^2 - 1) + P_k * sqrt(D_k), norm +1.
       Valid for D_k = 3 mod 8 (prime). */
    Rexact = log((pk^2 - 1) + pk * sqrt(d));
    print("R_exact = ", Rexact);
    print("R_asympt = ", 2 * k * log(1 + sqrt(2)));

    df = quaddisc(d);
    nd = #Str(abs(df));

    if(nd > digit_threshold,
        print("CLASS_NUMBER_UNFEASIBLE: discriminant has ", nd,
              " digits; quadclassunit would be too slow.");
        print("=> Only exact regulator is available at this size.");
        return;
    );

    v = quadclassunit(df);      /* returns [h, cyc, gen, reg] (assumes GRH) */
    h = v[1];
    L = h * Rexact / sqrt(d);   /* class number formula: 2 h R / sqrt(disc) */

    print("h = ", h);
    print("L(1,chi) = ", L);
}

/* Indices k for which D_k is prime (from the paper's data) */
analyse_quad(3);
print("");
analyse_quad(5);
print("");
analyse_quad(7);
print("");
analyse_quad(27);
print("");
analyse_quad(31);
print("");
analyse_quad(39);
print("");
analyse_quad(83);   /* large, should trigger the infeasibility path */

quit();
"""

# Write temporary GP script
gp_filename = "calcul_quadratique.gp"
try:
    with open(gp_filename, "w") as f:
        f.write(gp_script)
except OSError as e:
    print(f"Failed to write GP script: {e}", file=sys.stderr)
    sys.exit(1)

# Execute GP
try:
    result = subprocess.run(
        ["gp", "-q", gp_filename],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=False
    )
except FileNotFoundError:
    print("PARI/GP executable not found.", file=sys.stderr)
    sys.exit(1)

# Print GP output to stdout
if result.stdout:
    print(result.stdout, end="")

# Print any GP errors to stderr
if result.stderr or result.returncode != 0:
    print("---- GP messages ----", file=sys.stderr)
    if result.stderr:
        print(result.stderr, file=sys.stderr)
    print("Return code:", result.returncode, file=sys.stderr)

# Clean up temporary file
try:
    import os
    os.remove(gp_filename)
except OSError:
    pass