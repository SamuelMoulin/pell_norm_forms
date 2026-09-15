#!/bin/bash
set -euo pipefail

# ----------------------------------------------------------------------
# Deploy.sh – Paper 01
# Generates ECPP certificates for Pell norm PRP candidates.
# Usage (from scripts/Paper_01/):
#   ./crible_nsw_omp 10000 100000000 | ./Deploy.sh
# ----------------------------------------------------------------------

command -v gp >/dev/null 2>&1 || { echo "ERROR: PARI/GP not found" >&2; exit 1; }
command -v zip >/dev/null 2>&1 || { echo "ERROR: zip not found" >&2; exit 1; }

GP_SCRIPT="generateur_certificats.gp"
CANDIDATE_FILE="candidates_prp.txt"
[ -f "$GP_SCRIPT" ] || { echo "ERROR: $GP_SCRIPT missing" >&2; exit 1; }

# Extract PRP indices from stdin (output of crible_nsw_omp)
grep -oP '^\d+(?= : PRP)' > "$CANDIDATE_FILE"
if [ ! -s "$CANDIDATE_FILE" ]; then
    echo "ERROR: no candidates found" >&2
    exit 1
fi

echo "Generating certificates for $(wc -l < "$CANDIDATE_FILE") candidates..."
gp -q "$GP_SCRIPT"

echo "Archiving certificates..."
zip -q Dk_ECPP_certificates.zip ECPP_k_*.cert
rm -f ECPP_k_*.cert "$CANDIDATE_FILE"
echo "Done. Archive: Dk_ECPP_certificates.zip"