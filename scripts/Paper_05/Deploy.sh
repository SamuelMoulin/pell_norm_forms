#!/bin/bash
set -euo pipefail

command -v gp >/dev/null 2>&1 || { echo "ERR_MISSING_PARI_GP" >&2; exit 1; }
command -v zip >/dev/null 2>&1 || { echo "ERR_MISSING_ZIP" >&2; exit 1; }
[ -f generateur_certificats.gp ] || { echo "ERR_MISSING_GP_SCRIPT" >&2; exit 1; }

gp -q < generateur_certificats.gp

zip -q Dk_ECPP_certificates.zip ECPP_k_*.cert
rm -f ECPP_k_*.cert