// Audit [M] complementaire (TN02 v5.0, section 6.1, "Numerical check") : canal E, ell = 7,
// contre le symbole de Legendre (3/p), sur un echantillon plus long que le script Python.
// Pour chaque premier p <= X avec (2/p) = (5/p) = 1 et p = 1 (mod 7) :
//   echec de C_7  <=>  v7(ord_p phi) > v7(ord_p eps),  eps = 1 + sqrt(2), phi = (1 + sqrt(5))/2,
// compte par classe (3/p) = -1 / +1. Taux theorique conditionnel a p = 1 (mod 7) : 6(1 - lambda_7) = 7/57.
// Arithmetique entiere uniquement (crible segmente, __int128 pour les produits modulaires).
// Reproduit exactement les comptages "E tau3=..." de check_disjointness_odd_ell.py a 2e8 et 4e8.
// Compilation : gcc -O2 -Wall -Wextra -Werror check_tau3_ell7.c -o check_tau3_ell7
// Usage       : ./check_tau3_ell7 20000000000   (environ 5 min ; lignes cumulatives aux paliers)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;
static inline u64 mm(u64 a, u64 b, u64 p) { return (u64)((u128)a * b % p); }
static u64 pw(u64 a, u64 e, u64 p) { u64 r = 1; a %= p; while (e) { if (e & 1) r = mm(r, a, p); a = mm(a, a, p); e >>= 1; } return r; }
static u64 isqrt64(u64 n) { u64 r = 0, b = (u64)1 << 62; while (b > n) b >>= 2; while (b) { if (n >= r + b) { n -= r + b; r = (r >> 1) + b; } else r >>= 1; b >>= 2; } return r; }
static u64 sqrtm(u64 a, u64 p) {  // Tonelli-Shanks, a residu quadratique mod p
  a %= p; if (p % 4 == 3) return pw(a, (p + 1) / 4, p);
  u64 q = p - 1; int s = 0; while (!(q & 1)) { q >>= 1; s++; }
  u64 z = 2; while (pw(z, (p - 1) / 2, p) != p - 1) z++;
  int m = s; u64 c = pw(z, q, p), t = pw(a, q, p), r = pw(a, (q + 1) / 2, p);
  while (t != 1) {
    int i = 0; u64 t2 = t; while (t2 != 1) { t2 = mm(t2, t2, p); i++; }
    u64 b = c; for (int j = 0; j < m - i - 1; j++) b = mm(b, b, p);
    m = i; c = mm(b, b, p); t = mm(t, c, p); r = mm(r, b, p);
  }
  return r;
}
static int vord7(u64 x, u64 p, int s) {  // valuation 7-adique de ord_p(x), s = v7(p-1)
  u64 d = p - 1; for (int i = 0; i < s; i++) d /= 7;
  u64 y = pw(x, d, p); int j = 0; while (y != 1) { y = pw(y, 7, p); j++; } return j;
}
static u64 cnt[2][2];  // [ (3/p) = +1 ][ echec ]
static void line(u64 X) {
  printf("X=%llu  (3/p)=-1: n=%llu echecs=%llu  (3/p)=+1: n=%llu echecs=%llu\n", (unsigned long long)X,
         (unsigned long long)(cnt[0][0] + cnt[0][1]), (unsigned long long)cnt[0][1],
         (unsigned long long)(cnt[1][0] + cnt[1][1]), (unsigned long long)cnt[1][1]);
  fflush(stdout);
}
int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s X\n", argv[0]); return 2; }
  const u64 X = strtoull(argv[1], 0, 10), SEG = (u64)1 << 24, R = isqrt64(X) + 1;
  char *small = calloc(R + 1, 1); u64 *pr = malloc(sizeof(u64) * (R + 1)); size_t np = 0;
  if (!small || !pr) return 1;
  for (u64 i = 2; i <= R; i++) if (!small[i]) { pr[np++] = i; for (u64 j = i * i; j <= R; j += i) small[j] = 1; }
  char *seg = malloc(SEG); if (!seg) return 1;
  const u64 marks[] = {200000000ULL, 400000000ULL, 1000000000ULL, 2000000000ULL, 4000000000ULL,
                       10000000000ULL, 20000000000ULL, 50000000000ULL, 100000000000ULL};
  size_t mk = 0;
  printf("Canal E, ell = 7, contre (3/p) ; taux theorique conditionnel a p = 1 (mod 7) : 7/57\n");
  for (u64 lo = 0; lo <= X; lo += SEG) {
    u64 hi = lo + SEG - 1; if (hi > X) hi = X;
    memset(seg, 1, hi - lo + 1);
    for (size_t k = 0; k < np; k++) {
      u64 q = pr[k]; if (q * q > hi) break;
      u64 st = (lo + q - 1) / q * q; if (st < q * q) st = q * q;
      for (u64 j = st; j <= hi; j += q) seg[j - lo] = 0;
    }
    if (lo == 0) seg[0] = seg[1] = 0;
    for (u64 p = lo; p <= hi; p++) {
      while (mk < sizeof marks / sizeof *marks && marks[mk] < X && p > marks[mk]) line(marks[mk++]);
      if (!seg[p - lo] || p < 11 || p % 7 != 1) continue;
      if (pw(2, (p - 1) / 2, p) != 1 || pw(5, (p - 1) / 2, p) != 1) continue;
      int t3 = pw(3, (p - 1) / 2, p) == 1;
      u64 d = p - 1; int s = 0; while (d % 7 == 0) { d /= 7; s++; }
      u64 eps = (1 + sqrtm(2, p)) % p;
      u64 phi = mm((1 + sqrtm(5, p)) % p, (p + 1) / 2, p);
      cnt[t3][vord7(phi, p, s) > vord7(eps, p, s)]++;
    }
  }
  line(X);
  return 0;
}
