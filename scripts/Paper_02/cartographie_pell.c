#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>

// Puissance modulaire sûre (base déjà positive)
static inline int64_t pow_mod(int64_t base, int64_t exp, int64_t mod) {
    int64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1) res = (int64_t)(((__int128)res * base) % mod);
        base = (int64_t)(((__int128)base * base) % mod);
        exp >>= 1;
    }
    return res;
}

// Racine carrée mod p via Tonelli-Shanks
static int64_t mod_sqrt(int64_t a, int64_t p) {
    if (p == 2) return a % 2;
    if (pow_mod(a, (p - 1) / 2, p) != 1) return -1;
    int64_t q = p - 1, s = 0;
    while ((q & 1) == 0) { s++; q >>= 1; }
    if (s == 1) return pow_mod(a, (p + 1) / 4, p);
    int64_t z = 2;
    while (pow_mod(z, (p - 1) / 2, p) != p - 1) {
        if (++z >= p) return -1;
    }
    int64_t c = pow_mod(z, q, p);
    int64_t r = pow_mod(a, (q + 1) / 2, p);
    int64_t t = pow_mod(a, q, p);
    int64_t m = s;
    while (t != 1) {
        int64_t t2 = t, i = 0;
        for (i = 1; i < m; i++) {
            t2 = (int64_t)(((__int128)t2 * t2) % p);
            if (t2 == 1) break;
        }
        if (i == m) return -1;
        int64_t b = c;
        for (int64_t j = 0; j < m - i - 1; j++)
            b = (int64_t)(((__int128)b * b) % p);
        r = (int64_t)(((__int128)r * b) % p);
        c = (int64_t)(((__int128)b * b) % p);
        t = (int64_t)(((__int128)t * c) % p);
        m = i;
    }
    return r;
}

int main(int argc, char **argv) {
    int64_t limit = 100000000; // par défaut 10^8
    if (argc > 1) limit = atoll(argv[1]);
    if (limit <= 0 || (uint64_t)limit > (SIZE_MAX / sizeof(uint8_t))) {
        fprintf(stderr, "Limite invalide.\n");
        return 1;
    }

    // Crible
    uint8_t *sieve = calloc(limit, sizeof(uint8_t));
    if (!sieve) { perror("calloc"); return 1; }
    for (uint64_t i = 2; i <= (uint64_t)limit / i; i++) {
        if (sieve[i] == 0) {
            for (uint64_t j = i * i; j < (uint64_t)limit; j += i)
                sieve[j] = 1;
        }
    }

    // Ouverture du fichier CSV
    FILE *out = fopen("cartographie_pell.csv", "w");
    if (!out) { perror("fopen"); free(sieve); return 1; }
    fprintf(out, "module,etat,periode,k_plus,k_moins\n");

    // Boucle principale sur les premiers p>=3
    for (int64_t p = 3; p < limit; p++) {
        if (sieve[p] != 0) continue;
        if (p % 8 != 1 && p % 8 != 7) continue;

        int64_t r = mod_sqrt(2, p);
        if (r == -1) continue; // ne devrait pas arriver

        int64_t neg_r = (p - r) % p;
        int64_t prev = 0, curr = 1;
        int64_t k = 1;
        int64_t k_plus = -1, k_minus = -1;
        int64_t period = 0;

        while (1) {
            if (curr == r && k_plus == -1) k_plus = k;
            if (curr == neg_r && k_minus == -1) k_minus = k;
            int64_t next = (int64_t)(((__int128)2 * curr + prev) % p);
            prev = curr;
            curr = next;
            k++;
            if (prev == 0 && curr == 1) {
                period = k - 1;
                break;
            }
            if (k > 2 * p + 2) {
                fprintf(stderr, "ERREUR: dépassement période pour p=%" PRId64 "\n", p);
                return 1;
            }
        }

        if (k_plus == -1 && k_minus == -1) {
            fprintf(out, "%" PRId64 ",ORBITE_MORTE,%" PRId64 ",-1,-1\n", p, period);
        } else if (k_plus == -1 || k_minus == -1) {
            fprintf(out, "%" PRId64 ",ASYMETRIE,%" PRId64 ",%" PRId64 ",%" PRId64 "\n", p, period, k_plus, k_minus);
        } else {
            if ((k_plus & 1) == 0 && (k_minus & 1) == 0) {
                fprintf(out, "%" PRId64 ",OBSTRUCTION,%" PRId64 ",%" PRId64 ",%" PRId64 "\n", p, period, k_plus, k_minus);
            } else {
                fprintf(out, "%" PRId64 ",LIBRE,%" PRId64 ",%" PRId64 ",%" PRId64 "\n", p, period, k_plus, k_minus);
            }
        }
    }

    fclose(out);
    free(sieve);
    fprintf(stderr, "Terminé.\n");
    return 0;
}