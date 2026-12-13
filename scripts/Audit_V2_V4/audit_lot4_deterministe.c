/*
 * audit_lot4_deterministe.c
 * Projet : pell_norm_forms — Lot 4 (Sous-lots 4A et 4C)
 *
 * Audit deterministe en arithmetique entiere pure (ZERO virgule flottante :
 * aucun float, aucun double, aucun <math.h>).
 *
 * Controles effectues :
 * 1. Cas temoins explicites p = 17, 41, 73, 97 : Frobenius dans F_{p^2} sur
 * les racines primitives 16-iemes de l'unite, symboles de Legendre de
 * alpha*(1+alpha), eps, xi, xi*eps, et valuations (s, a_eps, a_xi, a_3).
 * 2. Verification directe par recurrence de Pell (P_k^2 - 2 mod p) contre les
 * detecteurs exacts d'ordre multiplicatif de Sylow pour tout p <= 25 000.
 * 3. Protocole de Special-Prime Corrections a zero exception sur :
 * - chi_2 = chi_3 = 1, p < 1.5 * 10^6 (n = 28 458 ; verrou mod 24 sur
 * p > 24 : n = 28 457 = 14 183 [+1] + 14 274 [-1]) + reproduction du
 * rejet deterministe de la fausse condition v2 (8 393 desaccords,
 * premier contre-exemple p = 73) ;
 * - chi_2 = chi_5 = 1, p < 1.2 * 10^6 (n = 23 189) ;
 * - strate triple chi_2 = chi_3 = chi_5 = 1, p < 1.2 * 10^6 (n = 11 545)
 * et p < 1.5 * 10^6 (n = 14 151 = 7 017 [+1] + 7 134 [-1]).
 * 4. Mesure directe unifiee de delta_2(X) et du biais de Tchebychev sur
 * echantillon fini jusqu'a X = 25 000 000 (1 565 927 nombres premiers).
 *
 * Compilation :
 * gcc -O3 -Wall -Wextra -Werror audit_lot4_deterministe.c -o audit_lot4_deterministe
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static inline uint64_t mod_mul(uint64_t a, uint64_t b, uint64_t m) {
 return (uint64_t)((unsigned __int128)a * b % m);
}

static uint64_t mod_pow(uint64_t base, uint64_t exp, uint64_t mod) {
 uint64_t res = 1 % mod;
 base %= mod;
 while (exp > 0) {
 if (exp & 1ULL) {
 res = mod_mul(res, base, mod);
 }
 base = mod_mul(base, base, mod);
 exp >>= 1;
 }
 return res;
}

static int legendre_u64(uint64_t a, uint64_t p) {
 a %= p;
 if (a == 0) return 0;
 return (mod_pow(a, (p - 1) / 2, p) == 1) ? 1 : -1;
}

/* Racine carree modulaire exacte (Tonelli-Shanks) retournant la plus petite branche < p/2 */
static uint64_t tonelli_shanks_min(uint64_t n, uint64_t p) {
 n %= p;
 if (n == 0) return 0;
 uint64_t r;
 if ((p & 3ULL) == 3ULL) {
 r = mod_pow(n, (p + 1) / 4, p);
 } else {
 uint64_t q = p - 1;
 int s = 0;
 while ((q & 1ULL) == 0) {
 q >>= 1;
 s++;
 }
 uint64_t z = 2;
 while (mod_pow(z, (p - 1) / 2, p) != p - 1) {
 z++;
 }
 int m = s;
 uint64_t c = mod_pow(z, q, p);
 uint64_t t = mod_pow(n, q, p);
 r = mod_pow(n, (q + 1) / 2, p);
 while (t != 1) {
 int i = 1;
 uint64_t tt = mod_mul(t, t, p);
 while (tt != 1) {
 tt = mod_mul(tt, tt, p);
 i++;
 }
 uint64_t b = mod_pow(c, 1ULL << (m - i - 1), p);
 m = i;
 c = mod_mul(b, b, p);
 t = mod_mul(t, c, p);
 r = mod_mul(r, b, p);
 }
 }
 if (r > p - r) {
 r = p - r;
 }
 return r;
}

/* Affichage rationnel en virgule fixe a 6 decimales par division entiere arrondie */
static void print_ratio_6(uint64_t num, uint64_t den) {
 if (den == 0) {
 printf("N/A");
 return;
 }
 unsigned __int128 scaled = ((unsigned __int128)num * 1000000ULL + (den / 2)) / den;
 uint64_t int_part = (uint64_t)(scaled / 1000000ULL);
 uint64_t frac_part = (uint64_t)(scaled % 1000000ULL);
 printf("%llu.%06llu", (unsigned long long)int_part, (unsigned long long)frac_part);
}

/* Racine carree entiere exacte floor(sqrt(x)) sur 128 bits pour erreur standard entiere */
static uint64_t isqrt_u128(unsigned __int128 x) {
 if (x == 0) return 0;
 unsigned __int128 r = x;
 unsigned __int128 y = (r + 1) >> 1;
 while (y < r) {
 r = y;
 y = (r + x / r) >> 1;
 }
 return (uint64_t)r;
}

/* Affichage de l'erreur standard binomiale sqrt(k*(n-k)/n^3) a 6 decimales sans flottants */
static void print_se_6(uint64_t k, uint64_t n) {
 if (n == 0) {
 printf("0.000000");
 return;
 }
 /* On calcule round(10^6 * sqrt(k*(n-k)/n^3)) = isqrt(10^12 * k*(n-k) / n^3) */
 unsigned __int128 num = (unsigned __int128)k * (n - k);
 /* Découpage pour eviter tout debordement 128 bits jusqu'a n ~ 10^8 */
 unsigned __int128 step1 = (num * 1000000ULL) / n;
 unsigned __int128 step2 = (step1 * 1000000ULL + (n / 2)) / n;
 unsigned __int128 step3 = (step2 + (n / 2)) / n;
 uint64_t se_micro = isqrt_u128(step3);
 printf("%llu.%06llu",
 (unsigned long long)(se_micro / 1000000ULL),
 (unsigned long long)(se_micro % 1000000ULL));
}

/* Arithmetique dans F_{p^2} = F_p[u] / (u^2 - ns) pour auditer zeta_16 quand p == 9 (mod 16) */
typedef struct {
 uint64_t a;
 uint64_t b;
} fp2_t;

static fp2_t fp2_mul(fp2_t x, fp2_t y, uint64_t ns, uint64_t p) {
 fp2_t r;
 uint64_t ac = mod_mul(x.a, y.a, p);
 uint64_t bd = mod_mul(mod_mul(x.b, y.b, p), ns, p);
 r.a = (ac + bd) % p;
 r.b = (mod_mul(x.a, y.b, p) + mod_mul(x.b, y.a, p)) % p;
 return r;
}

static fp2_t fp2_pow(fp2_t base, uint64_t exp, uint64_t ns, uint64_t p) {
 fp2_t res = {1, 0};
 while (exp > 0) {
 if (exp & 1ULL) res = fp2_mul(res, base, ns, p);
 base = fp2_mul(base, base, ns, p);
 exp >>= 1;
 }
 return res;
}

static uint64_t mult_order(uint64_t x, uint64_t pm1, const uint32_t *facs, int nf, uint64_t p) {
 uint64_t ord = pm1;
 for (int i = 0; i < nf; i++) {
 uint32_t q = facs[i];
 while (ord % q == 0 && mod_pow(x, ord / q, p) == 1) {
 ord /= q;
 }
 }
 return ord;
}

static int v_l_u64(uint64_t x, uint32_t l, int cap) {
 if (x == 0) return cap;
 int v = 0;
 while (x % l == 0 && v < cap) {
 x /= l;
 v++;
 }
 return v;
}

static void audit_witness_prime(uint64_t p) {
 uint64_t pm1 = p - 1;
 uint32_t facs[16];
 int nf = 0;
 uint64_t tmp = pm1;
 for (uint32_t d = 2; (uint64_t)d * d <= tmp; d++) {
 if (tmp % d == 0) {
 facs[nf++] = d;
 while (tmp % d == 0) tmp /= d;
 }
 }
 if (tmp > 1) facs[nf++] = (uint32_t)tmp;

 int s = v_l_u64(pm1, 2, 64);
 int s3 = v_l_u64(pm1, 3, 64);

 /* Recherche de la plus petite racine primitive g modulo p */
 uint64_t g = 2;
 for (; g < p; g++) {
 int ok = 1;
 for (int i = 0; i < nf; i++) {
 if (mod_pow(g, pm1 / facs[i], p) == 1) {
 ok = 0;
 break;
 }
 }
 if (ok) break;
 }

 /* Racine primitive 8-ieme zeta_8 = g^((p-1)/8) et alpha = zeta_8 + zeta_8^{-1} */
 uint64_t z8 = mod_pow(g, pm1 / 8, p);
 uint64_t z8_inv = mod_pow(z8, p - 2, p);
 uint64_t alpha = (z8 + z8_inv) % p;
 uint64_t eps = (1 + alpha) % p;
 uint64_t eps_conj = (p + 1 - alpha) % p;
 uint64_t alpha_eps = mod_mul(alpha, eps, p);

 /* Construction explicite de zeta_16 dans F_{p^2} = F_p[u]/(u^2 - z8) si s == 3, ou dans F_p si s >= 4 */
 int frob_u16_ratio = 0; /* +1 si Frob(u16) = +u16, -1 si Frob(u16) = -u16 */
 uint64_t u16_sq_mod_p = 0;
 if (s >= 4) {
 uint64_t z16 = mod_pow(g, pm1 / 16, p);
 uint64_t u16 = (z16 + mod_pow(z16, p - 2, p)) % p;
 uint64_t u16_frob = mod_pow(u16, p, p);
 u16_sq_mod_p = mod_mul(u16, u16, p);
 frob_u16_ratio = (u16_frob == u16) ? 1 : -1;
 } else {
 /* z8 est non-carre dans F_p car s = 3 : F_{p^2} = F_p[u]/(u^2 - z8), ou u = zeta_16 */
 fp2_t z16 = {0, 1};
 fp2_t z16_inv = {0, z8_inv}; /* car (z8_inv * u) * u = z8_inv * z8 = 1 */
 fp2_t u16 = {(z16.a + z16_inv.a) % p, (z16.b + z16_inv.b) % p};
 fp2_t u16_sq = fp2_mul(u16, u16, z8, p);
 fp2_t u16_frob = fp2_pow(u16, p, z8, p);
 u16_sq_mod_p = u16_sq.a; /* partie dans F_p (u16_sq.b == 0) */
 if (u16_frob.a == u16.a && u16_frob.b == u16.b) {
 frob_u16_ratio = 1;
 } else if (u16_frob.a == (p - u16.a) % p && u16_frob.b == (p - u16.b) % p) {
 frob_u16_ratio = -1;
 }
 }

 uint64_t ord_eps = mult_order(eps, pm1, facs, nf, p);
 uint64_t ind_eps = pm1 / ord_eps;
 int a_eps = v_l_u64(ind_eps, 2, s);

 uint64_t ord_eps_c = mult_order(eps_conj, pm1, facs, nf, p);
 uint64_t ind_eps_c = pm1 / ord_eps_c;
 int a_eps_c = v_l_u64(ind_eps_c, 2, s);

 printf(" p = %llu (p mod 16 = %llu, p mod 24 = %llu, s = %d, s3 = %d, g = %llu)\n",
 (unsigned long long)p, (unsigned long long)(p % 16), (unsigned long long)(p % 24),
 s, s3, (unsigned long long)g);
 printf(" zeta_8 = %llu, alpha = zeta_8 + zeta_8^-1 = %llu (alpha^2 mod p = %llu)\n",
 (unsigned long long)z8, (unsigned long long)alpha,
 (unsigned long long)mod_mul(alpha, alpha, p));
 printf(" eps = 1+alpha = %llu (ord=%llu, a_eps=%d), conj(eps) = %llu (ord=%llu, a_conj=%d), eps*conj(eps) mod p = %llu\n",
 (unsigned long long)eps, (unsigned long long)ord_eps, a_eps,
 (unsigned long long)eps_conj, (unsigned long long)ord_eps_c, a_eps_c,
 (unsigned long long)mod_mul(eps, eps_conj, p));
 printf(" u16^2 = %llu == alpha*(1+alpha) = %llu | Frob_p(u16)/u16 = %+d | Leg(alpha) = %+d, Leg(eps) = %+d, Leg(alpha*eps) = %+d\n",
 (unsigned long long)u16_sq_mod_p, (unsigned long long)alpha_eps,
 frob_u16_ratio, legendre_u64(alpha, p), legendre_u64(eps, p), legendre_u64(alpha_eps, p));

 if (legendre_u64(3, p) == 1) {
 uint64_t sq3 = tonelli_shanks_min(3, p);
 uint64_t eps3 = (2 + sq3) % p;
 uint64_t xi = mod_mul((1 + sq3) % p, mod_pow(alpha, p - 2, p), p);
 uint64_t ord_xi = mult_order(xi, pm1, facs, nf, p);
 uint64_t ind_xi = pm1 / ord_xi;
 int a_xi = v_l_u64(ind_xi, 2, s);
 uint64_t ord_3 = mult_order(eps3, pm1, facs, nf, p);
 uint64_t ind_3 = pm1 / ord_3;
 int a_3 = v_l_u64(ind_3, 2, s);
 int true_ii = ((a_3 <= s - 2 && a_eps == a_3) || (a_3 >= s - 1 && a_eps >= s - 1)) ? 1 : 0;
 int false_v2 = (s == 1) ? (a_3 >= a_eps) : (a_3 >= a_eps + 1);
 printf(" [chi_3 = +1] sqrt(3)=%llu, xi=%llu (a_xi=%d, Leg(xi)=%+d), eps3=xi^2=%llu (a_3=%d), Leg(xi*eps)=%+d\n",
 (unsigned long long)sq3, (unsigned long long)xi, a_xi, legendre_u64(xi, p),
 (unsigned long long)eps3, a_3, legendre_u64(mod_mul(xi, eps, p), p));
 printf(" [Canal impair] Prop.3(ii) exacte = %d | Fausse condition v2 (Remarque 5) = %d\n",
 true_ii, false_v2);
 }
 if (legendre_u64(5, p) == 1) {
 uint64_t sq5 = tonelli_shanks_min(5, p);
 uint64_t phi = mod_mul((1 + sq5) % p, (p + 1) / 2, p);
 uint64_t phi3 = (2 + sq5) % p;
 uint64_t ord_phi3 = mult_order(phi3, pm1, facs, nf, p);
 uint64_t ind_phi3 = pm1 / ord_phi3;
 int a_phi = v_l_u64(ind_phi3, 2, s);
 int min_ae = (a_eps + 1 < s - 1) ? (a_eps + 1) : (s - 1);
 int even_ii = (a_phi >= min_ae) ? 1 : 0;
 printf(" [chi_5 = +1] sqrt(5)=%llu, phi=%llu (Leg(phi)=%+d), phi^3=%llu (a_phi=%d) | Prop.2(ii) = %d\n",
 (unsigned long long)sq5, (unsigned long long)phi, legendre_u64(phi, p),
 (unsigned long long)phi3, a_phi, even_ii);
 }
}

int main(void) {
 printf("=============================================================================\n");
 printf("LOT 4 — AUDIT DETERMINISTE EN ARITHMETIQUE ENTIERE PURE (ZERO FLOTTANT)\n");
 printf("=============================================================================\n\n");

 printf("[1] SOUS-LOT 4A.1 — CAS TEMOINS EXPLICITES (p = 17, 41, 73, 97)\n");
 audit_witness_prime(17);
 audit_witness_prime(41);
 audit_witness_prime(73);
 audit_witness_prime(97);

 const uint32_t LIMIT = 25000000;
 uint32_t *spf = (uint32_t *)calloc(LIMIT + 1, sizeof(uint32_t));
 if (!spf) {
 fprintf(stderr, "Erreur d'allocation memoire.\n");
 return 1;
 }
 for (uint32_t i = 2; i <= LIMIT; i++) {
 if (!spf[i]) {
 spf[i] = i;
 if ((uint64_t)i * i <= LIMIT) {
 for (uint32_t j = i * i; j <= LIMIT; j += i) {
 if (!spf[j]) spf[j] = i;
 }
 }
 }
 }

 /* Compteurs du protocole Special-Prime Corrections */
 uint64_t pell_direct_mismatches = 0;
 uint64_t pell_direct_tested = 0;
 uint64_t biquad_law_exceptions = 0;

 uint64_t n_x23_15 = 0, disag_odd_15 = 0, a3_zero_15 = 0;
 uint64_t disag_rem5_15 = 0, first_rem5_ce = 0;
 uint64_t n_lock_15 = 0, lock_exc_15 = 0, n_lock_p1 = 0, n_lock_m1 = 0;
 uint64_t c2_x23_15 = 0, odd_hit_x23_15 = 0;
 uint64_t c2_p1 = 0, c3_p1 = 0, c23_p1 = 0, c2_m1 = 0, c3_m1 = 0;

 uint64_t n_x25_12 = 0, disag_even_12 = 0, e2_x25_12 = 0, even_hit_x25_12 = 0;
 uint64_t n_tri_12 = 0, j2_tri_12 = 0;
 uint64_t n_tri_15 = 0, n_tri_15_p1 = 0, n_tri_15_m1 = 0, disag_tri_15 = 0;
 uint64_t inter_tri_15 = 0, inter_tri_p1 = 0, inter_tri_m1 = 0;
 uint64_t even_tri_15 = 0, odd_tri_15 = 0;

 /* Compteurs globaux multi-echelles pour delta_2(X) et biais de Tchebychev */
 uint64_t tot_primes = 0, div_primes = 0;
 uint64_t tot_odd_primes = 0, div_odd_primes = 0;
 uint64_t cnt_x25 = 0, cnt_hit_e = 0;
 uint64_t cnt_x23 = 0, cnt_hit_o = 0;
 uint64_t cnt_tri = 0, cnt_hit_eo = 0;

 const uint32_t cuts[] = {
 100000, 300000, 1000000, 1200000, 1500000, 3000000, 10000000, 25000000
 };
 const int n_cuts = (int)(sizeof(cuts) / sizeof(cuts[0]));
 int cut_idx = 0;

 printf("\n[2] SOUS-LOT 4C — TRAJECTOIRE EXACTE DE delta_2(X) ET DES POIDS DE TCHEBYCHEV\n");
 printf(" Borne X | pi(X) | Diviseurs (delta_2 ± SE) | w_E (vs 1/4) | w_O (vs 1/4) | w_tri (vs 1/8)\n");
 printf(" -----------+---------+-------------------------------+--------------+--------------+--------------\n");

 for (uint32_t p = 2; p <= LIMIT; p++) {
 if (spf[p] != p) continue;

 while (cut_idx < n_cuts && p > cuts[cut_idx]) {
 printf(" %10u | %7llu | %7llu / %7llu (",
 cuts[cut_idx],
 (unsigned long long)tot_primes,
 (unsigned long long)div_primes,
 (unsigned long long)tot_primes);
 print_ratio_6(div_primes, tot_primes);
 printf(" ± ");
 print_se_6(div_primes, tot_primes);
 printf(") | ");
 print_ratio_6(cnt_x25, tot_primes);
 printf(" | ");
 print_ratio_6(cnt_x23, tot_primes);
 printf(" | ");
 print_ratio_6(cnt_tri, tot_primes);
 printf("\n");
 cut_idx++;
 }

 int hit_even = 0;
 int hit_odd = 0;

 if (p == 2) {
 hit_even = 1; /* D_2 = 2 */
 } else if (p > 5 && (p % 8 == 1 || p % 8 == 7)) {
 int x3 = (p % 12 == 1 || p % 12 == 11) ? 1 : -1;
 int x5 = (p % 5 == 1 || p % 5 == 4) ? 1 : -1;

 uint32_t pm1 = p - 1;
 uint32_t facs[16];
 int nf = 0;
 uint32_t tmp = pm1;
 while (tmp > 1) {
 uint32_t q = spf[tmp];
 while (tmp % q == 0) tmp /= q;
 facs[nf++] = q;
 }
 int s = v_l_u64(pm1, 2, 32);
 int s3 = v_l_u64(pm1, 3, 32);

 uint64_t sq2 = tonelli_shanks_min(2, p);
 uint64_t eps = (1 + sq2) % p;

 /* Controle deterministe du Corollaire 1.2 (loi biquadratique de sqrt(2)*eps pour p == 1 mod 8) */
 if (p < 1500000 && (p % 8 == 1)) {
 int leg_ae = legendre_u64(mod_mul(sq2, eps, p), p);
 int expected = (p % 16 == 1) ? 1 : -1;
 if (leg_ae != expected) biquad_law_exceptions++;
 }

 uint64_t e_ord = 0;
 uint64_t ind_eps = 0;
 int a_eps = 0;
 if (x3 == 1 || x5 == 1) {
 e_ord = mult_order(eps, pm1, facs, nf, p);
 ind_eps = pm1 / e_ord;
 a_eps = v_l_u64(ind_eps, 2, s);
 }

 int odd_cond_ii = 0;
 int even_cond_ii = 0;

 if (x3 == 1) {
 cnt_x23++;
 uint64_t sq3 = tonelli_shanks_min(3, p);
 uint64_t eps3 = (2 + sq3) % p;
 uint64_t eps3_inv = mod_pow(eps3, p - 2, p);
 uint64_t cands[4] = {eps3, (p - eps3) % p, eps3_inv, (p - eps3_inv) % p};

 int det_odd = 0;
 for (int k = 0; k < 4; k++) {
 uint64_t t = cands[k];
 if (e_ord & 1ULL) {
 if (mod_pow(t, e_ord, p) == 1) { det_odd = 1; break; }
 } else {
 if (mod_pow(t, e_ord, p) == 1 && mod_pow(t, e_ord / 2, p) == p - 1) {
 det_odd = 1;
 break;
 }
 }
 }
 hit_odd = det_odd;
 if (hit_odd) cnt_hit_o++;

 if (p < 1500000) {
 uint64_t ord3 = mult_order(eps3, pm1, facs, nf, p);
 uint64_t ind3 = pm1 / ord3;
 int a3 = v_l_u64(ind3, 2, s);

 int cond_i = 1;
 int c3_ok = 1;
 for (int i = 0; i < nf; i++) {
 uint32_t q = facs[i];
 if (q == 2) continue;
 int ve = v_l_u64(ind_eps, q, 32);
 int v3 = v_l_u64(ind3, q, 32);
 if (ve > v3) {
 cond_i = 0;
 if (q == 3) c3_ok = 0;
 }
 }
 odd_cond_ii = ((a3 <= s - 2 && a_eps == a3) || (a3 >= s - 1 && a_eps >= s - 1)) ? 1 : 0;
 int prop3 = (cond_i && odd_cond_ii) ? 1 : 0;
 int alt_v2_ii = (s == 1) ? (a3 >= a_eps) : (a3 >= a_eps + 1);
 int prop3_alt = (cond_i && alt_v2_ii) ? 1 : 0;

 n_x23_15++;
 if (det_odd != prop3) disag_odd_15++;
 if (a3 == 0) a3_zero_15++;
 if (det_odd != prop3_alt) {
 disag_rem5_15++;
 if (first_rem5_ce == 0) first_rem5_ce = p;
 }
 if (odd_cond_ii) c2_x23_15++;
 if (det_odd) odd_hit_x23_15++;

 if (p > 24) {
 n_lock_15++;
 uint32_t m24 = p % 24;
 if (!(m24 == 1 || m24 == 23)) lock_exc_15++;
 if ((m24 == 23) != (s == 1)) lock_exc_15++;
 if ((m24 == 23) != (s3 == 0)) lock_exc_15++;
 if (m24 == 1) {
 n_lock_p1++;
 if (odd_cond_ii) c2_p1++;
 if (c3_ok) c3_p1++;
 if (odd_cond_ii && c3_ok) c23_p1++;
 } else {
 n_lock_m1++;
 if (odd_cond_ii) c2_m1++;
 if (c3_ok) c3_m1++;
 }
 }
 }
 }

 if (x5 == 1) {
 cnt_x25++;
 uint64_t sq5 = tonelli_shanks_min(5, p);
 uint64_t phi3 = (2 + sq5) % p;
 uint64_t phi3_inv = mod_pow(phi3, p - 2, p);
 uint64_t cands[4] = {phi3, (p - phi3) % p, phi3_inv, (p - phi3_inv) % p};

 int det_even = 0;
 for (int k = 0; k < 4; k++) {
 uint64_t t = cands[k];
 if (e_ord & 1ULL) {
 if (mod_pow(t, e_ord, p) == 1) { det_even = 1; break; }
 } else {
 if (mod_pow(t, e_ord / 2, p) == 1) { det_even = 1; break; }
 }
 }
 hit_even = det_even;
 if (hit_even) cnt_hit_e++;

 if (p < 1500000) {
 uint64_t ord5 = mult_order(phi3, pm1, facs, nf, p);
 uint64_t ind5 = pm1 / ord5;
 int a_phi = v_l_u64(ind5, 2, s);
 int cond_i = 1;
 for (int i = 0; i < nf; i++) {
 uint32_t q = facs[i];
 if (q == 2) continue;
 int ve = v_l_u64(ind_eps, q, 32);
 int v5 = v_l_u64(ind5, q, 32);
 if (ve > v5) cond_i = 0;
 }
 int min_ae = (a_eps + 1 < s - 1) ? (a_eps + 1) : (s - 1);
 even_cond_ii = (a_phi >= min_ae) ? 1 : 0;
 int prop2 = (cond_i && even_cond_ii) ? 1 : 0;

 if (p < 1200000) {
 n_x25_12++;
 if (det_even != prop2) disag_even_12++;
 if (even_cond_ii) e2_x25_12++;
 if (det_even) even_hit_x25_12++;
 }
 if (x3 == 1) {
 if (p < 1200000) {
 n_tri_12++;
 if (even_cond_ii && odd_cond_ii) j2_tri_12++;
 }
 n_tri_15++;
 if ((det_even != prop2)) disag_tri_15++;
 if (hit_even) even_tri_15++;
 if (hit_odd) odd_tri_15++;
 if (hit_even && hit_odd) inter_tri_15++;
 if (p % 24 == 1) {
 n_tri_15_p1++;
 if (hit_even && hit_odd) inter_tri_p1++;
 } else {
 n_tri_15_m1++;
 if (hit_even && hit_odd) inter_tri_m1++;
 }
 }
 }
 }

 if (x3 == 1 && x5 == 1) {
 cnt_tri++;
 if (hit_even && hit_odd) cnt_hit_eo++;
 }
 }

 /* Verification directe par recurrence de Pell P_k mod p pour p <= 25 000 */
 if (p >= 3 && p <= 25000) {
 pell_direct_tested++;
 uint64_t p0 = 0, p1 = 1;
 int direct_div = 0;
 for (uint32_t k = 1; k <= 2 * p + 4; k++) {
 if (mod_mul(p1, p1, p) == 2 % p) {
 direct_div = 1;
 break;
 }
 uint64_t p2 = (2 * p1 + p0) % p;
 p0 = p1;
 p1 = p2;
 if (p0 == 0 && p1 == 1) break;
 }
 if (direct_div != (hit_even || hit_odd)) {
 pell_direct_mismatches++;
 }
 }

 tot_primes++;
 if (hit_even || hit_odd) div_primes++;
 if (p > 2) {
 tot_odd_primes++;
 if (hit_even || hit_odd) div_odd_primes++;
 }
 if (p == 299993) {
 /* Dernier nombre premier < 300 000 : temoin exact de 0.22523 sur premiers impairs */
 printf(" [Note X=300000 premiers impairs p>=3 : %llu / %llu = ",
 (unsigned long long)div_odd_primes, (unsigned long long)tot_odd_primes);
 print_ratio_6(div_odd_primes, tot_odd_primes);
 printf(", SE = ");
 print_se_6(div_odd_primes, tot_odd_primes);
 printf("]\n");
 }
 }

 while (cut_idx < n_cuts) {
 printf(" %10u | %7llu | %7llu / %7llu (",
 cuts[cut_idx],
 (unsigned long long)tot_primes,
 (unsigned long long)div_primes,
 (unsigned long long)tot_primes);
 print_ratio_6(div_primes, tot_primes);
 printf(" ± ");
 print_se_6(div_primes, tot_primes);
 printf(") | ");
 print_ratio_6(cnt_x25, tot_primes);
 printf(" | ");
 print_ratio_6(cnt_x23, tot_primes);
 printf(" | ");
 print_ratio_6(cnt_tri, tot_primes);
 printf("\n");
 cut_idx++;
 }

 printf("\n[3] SOUS-LOT 4A.2 — BILAN DETERMINISTE A ZERO EXCEPTION SUR LES POPULATIONS DE REFERENCE\n");
 printf(" * Equivalence recurrence directe P_k^2 - 2 mod p vs detecteurs Sylow (p <= 25000, n = %llu) : %llu exception\n",
 (unsigned long long)pell_direct_tested, (unsigned long long)pell_direct_mismatches);
 printf(" * Loi biquadratique Cor. 1.2 Leg(sqrt(2)*eps / p) sur p == 1 mod 8 (p < 1.5*10^6) : %llu exception\n",
 (unsigned long long)biquad_law_exceptions);
 printf(" * Canal impair chi_2=chi_3=1, p < 1.5*10^6 (n = %llu) :\n", (unsigned long long)n_x23_15);
 printf(" - Desaccords Prop. 3 (i)^(ii) vs loi locale : %llu / %llu\n",
 (unsigned long long)disag_odd_15, (unsigned long long)n_x23_15);
 printf(" - Verification Observation 1 (a_3 == 0) : %llu / %llu\n",
 (unsigned long long)a3_zero_15, (unsigned long long)n_x23_15);
 printf(" - Rejet fausse condition v2 (Remarque 5) : %llu desaccords / %llu (1er contre-exemple p = %llu)\n",
 (unsigned long long)disag_rem5_15, (unsigned long long)n_x23_15, (unsigned long long)first_rem5_ce);
 printf(" - Marginal 2-adique C_2 : %llu / %llu = ",
 (unsigned long long)c2_x23_15, (unsigned long long)n_x23_15);
 print_ratio_6(c2_x23_15, n_x23_15);
 printf(" (modele 17/28 = 0.607143)\n");
 printf(" - Taux impair global P(odd hit) : %llu / %llu = ",
 (unsigned long long)odd_hit_x23_15, (unsigned long long)n_x23_15);
 print_ratio_6(odd_hit_x23_15, n_x23_15);
 printf(" (modele 0.530887)\n");

 printf(" * Verrou modulo 24 sur chi_2=chi_3=1, 24 < p < 1.5*10^6 (n = %llu = %llu [+1] + %llu [-1]) :\n",
 (unsigned long long)n_lock_15, (unsigned long long)n_lock_p1, (unsigned long long)n_lock_m1);
 printf(" - Exceptions au verrou (p==-1 mod 24 <=> s=1 <=> s3=0) : %llu / %llu\n",
 (unsigned long long)lock_exc_15, (unsigned long long)n_lock_15);
 printf(" - Classe -1 mod 24 : C_2 = %llu/%llu, C_3 = %llu/%llu (1.000000 exact)\n",
 (unsigned long long)c2_m1, (unsigned long long)n_lock_m1,
 (unsigned long long)c3_m1, (unsigned long long)n_lock_m1);
 printf(" - Classe +1 mod 24 : P(C_2) = ");
 print_ratio_6(c2_p1, n_lock_p1);
 printf(" (3/14=0.214286), P(C_3) = ");
 print_ratio_6(c3_p1, n_lock_p1);
 printf(" (10/13=0.769231), P(C_2^C_3) = ");
 print_ratio_6(c23_p1, n_lock_p1);
 printf(" (15/91=0.164835)\n");

 printf(" * Canal pair chi_2=chi_5=1, p < 1.2*10^6 (n = %llu) :\n", (unsigned long long)n_x25_12);
 printf(" - Desaccords Prop. 2 (i)^(ii) vs loi locale : %llu / %llu\n",
 (unsigned long long)disag_even_12, (unsigned long long)n_x25_12);
 printf(" - Marginal 2-adique E_2 : %llu / %llu = ",
 (unsigned long long)e2_x25_12, (unsigned long long)n_x25_12);
 print_ratio_6(e2_x25_12, n_x25_12);
 printf(" (modele 19/28 = 0.678571)\n");

 printf(" * Strate triple chi_2=chi_3=chi_5=1 :\n");
 printf(" - p < 1.2*10^6 (n = %llu) : J_2 = %llu / %llu = ",
 (unsigned long long)n_tri_12, (unsigned long long)j2_tri_12, (unsigned long long)n_tri_12);
 print_ratio_6(j2_tri_12, n_tri_12);
 printf(" (modele 21/40 = 0.525000)\n");
 printf(" - p < 1.5*10^6 (n = %llu = %llu [+1] + %llu [-1], desaccords = %llu) :\n",
 (unsigned long long)n_tri_15, (unsigned long long)n_tri_15_p1,
 (unsigned long long)n_tri_15_m1, (unsigned long long)disag_tri_15);
 printf(" F = P(E inter O | triple) = %llu / %llu = ",
 (unsigned long long)inter_tri_15, (unsigned long long)n_tri_15);
 print_ratio_6(inter_tri_15, n_tri_15);
 printf(" | classe -1 : ");
 print_ratio_6(inter_tri_m1, n_tri_15_m1);
 printf(" | classe +1 : ");
 print_ratio_6(inter_tri_p1, n_tri_15_p1);
 printf("\n P(even | triple) = ");
 print_ratio_6(even_tri_15, n_tri_15);
 printf(" (modele 0.58854) | P(odd | triple) = ");
 print_ratio_6(odd_tri_15, n_tri_15);
 printf(" (modele 0.50858)\n");

 free(spf);
 return (pell_direct_mismatches == 0 && biquad_law_exceptions == 0 &&
 disag_odd_15 == 0 && a3_zero_15 == 0 && lock_exc_15 == 0 &&
 disag_even_12 == 0 && disag_tri_15 == 0) ? 0 : 1;
}
