#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>

typedef struct {
    uint32_t val;
    uint32_t j;
} Baby;

int cmp_baby(const void *a, const void *b) {
    Baby *A = (Baby *)a;
    Baby *B = (Baby *)b;
    if (A->val < B->val) return -1;
    if (A->val > B->val) return 1;
    if (A->j < B->j) return -1;
    if (A->j > B->j) return 1;
    return 0;
}

static inline int64_t pow_mod(int64_t base, int64_t exp, int64_t mod) {
    int64_t res = 1;
    base = (base % mod + mod) % mod;
    while (exp > 0) {
        if (exp & 1) res = (int64_t)(((__int128)res * base) % mod);
        base = (int64_t)(((__int128)base * base) % mod);
        exp >>= 1;
    }
    return res;
}

static int64_t mod_sqrt(int64_t a, int64_t p) {
    if (p == 2) return a % 2;
    if (pow_mod(a, (p - 1) / 2, p) != 1) return -1;
    int64_t q = p - 1, s = 0;
    while ((q & 1) == 0) { s++; q >>= 1; }
    if (s == 1) return pow_mod(a, (p + 1) / 4, p);
    int64_t z = 2;
    while (pow_mod(z, (p - 1) / 2, p) != p - 1) {
        if (++z >= p) {
            fprintf(stderr, "ERREUR: Non-residu introuvable pour module %" PRId64 "\n", p);
            return -1;
        }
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
        if (i == m) {
            fprintf(stderr, "ERREUR: Invariant viole pour module %" PRId64 "\n", p);
            return -1;
        }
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

int legendre(int64_t a, int64_t p) {
    int64_t res = pow_mod(a, (p - 1) / 2, p);
    if (res == p - 1) return -1;
    return res == 1 ? 1 : 0;
}

int find_first(Baby *arr, int m, uint32_t target) {
    int left = 0, right = m - 1;
    int res = -1;
    while (left <= right) {
        int mid = left + (right - left) / 2;
        if (arr[mid].val == target) {
            res = mid;
            right = mid - 1;
        } else if (arr[mid].val < target) {
            left = mid + 1;
        } else {
            right = mid - 1;
        }
    }
    return res;
}

int64_t bsgs_lookup(Baby *baby, int m, int64_t target, int64_t giant, int64_t p, int req_parity) {
    int64_t best_k = -1;
    int64_t cur = target;
    for (int i = 0; i <= m; i++) {
        int idx = find_first(baby, m, cur);
        if (idx != -1) {
            while (idx < m && baby[idx].val == cur) {
                int64_t k = (int64_t)i * m + baby[idx].j;
                if (k > 0) {
                    if (req_parity == -1 || (k % 2) == req_parity) {
                        if (best_k == -1 || k < best_k) {
                            best_k = k;
                        }
                    }
                }
                idx++;
            }
        }
        cur = (int64_t)(((__int128)cur * giant) % p);
    }
    return best_k;
}

#define MAX_M 10005
Baby baby[MAX_M];

int main(int argc, char **argv) {
    int64_t limit = 100000000;
    if (argc > 1) limit = atoll(argv[1]);
    if (limit <= 0 || (uint64_t)limit > (SIZE_MAX / sizeof(uint8_t))) {
        fprintf(stderr, "ERREUR: Limite invalide.\n");
        return 1;
    }

    uint8_t *sieve = calloc(limit, sizeof(uint8_t));
    if (!sieve) { 
        fprintf(stderr, "ERREUR: Echec allocation crible.\n"); 
        return 1; 
    }
    
    for (uint64_t i = 2; i <= (uint64_t)limit / i; i++) {
        if (sieve[i] == 0) {
            for (uint64_t j = i * i; j < (uint64_t)limit; j += i)
                sieve[j] = 1;
        }
    }

    FILE *out = fopen("cartographie_pell_opt.csv", "w");
    if (!out) { 
        fprintf(stderr, "ERREUR: Echec ouverture fichier de sortie.\n"); 
        free(sieve); 
        return 1; 
    }
    fprintf(out, "module,etat,periode,k_plus,k_moins\n");

    for (int64_t p = 3; p < limit; p++) {
        if (sieve[p] != 0) continue;
        if (p % 8 != 1 && p % 8 != 7) continue;

        int64_t r = mod_sqrt(2, p);
        if (r == -1) continue;

        int64_t epsilon = (1 + r) % p;
        int64_t g_inv = (r - 1 + p) % p;

        uint32_t m = 0;
        while ((uint64_t)m * m < (uint64_t)p) m++;
        if (m > MAX_M) {
            fprintf(stderr, "ERREUR: Depassement capacite buffer BSGS pour p=%" PRId64 ".\n", p);
            continue;
        }

        int64_t cur = 1;
        for (uint32_t j = 0; j < m; j++) {
            baby[j].val = cur;
            baby[j].j = j;
            cur = (int64_t)(((__int128)cur * epsilon) % p);
        }
        qsort(baby, m, sizeof(Baby), cmp_baby);

        int64_t giant = pow_mod(g_inv, m, p);
        int64_t ord_eps = bsgs_lookup(baby, m, 1, giant, p, -1);
        int64_t period = (ord_eps % 2 == 0) ? ord_eps : 2 * ord_eps;

        int64_t k_plus = -1;
        int64_t k_minus = -1;

        if (legendre(5, p) == 1) {
            int64_t s5 = mod_sqrt(5, p);
            int64_t t1 = (2 + s5) % p;
            int64_t t2 = (2 - s5 + p) % p;
            int64_t t3 = (p - 2 + s5) % p;
            int64_t t4 = (p - 2 - s5 + p) % p;

            int64_t kp1 = bsgs_lookup(baby, m, t1, giant, p, 0);
            int64_t kp2 = bsgs_lookup(baby, m, t2, giant, p, 0);
            int64_t km1 = bsgs_lookup(baby, m, t3, giant, p, 0);
            int64_t km2 = bsgs_lookup(baby, m, t4, giant, p, 0);

            if (kp1 != -1 && (k_plus == -1 || kp1 < k_plus)) k_plus = kp1;
            if (kp2 != -1 && (k_plus == -1 || kp2 < k_plus)) k_plus = kp2;
            if (km1 != -1 && (k_minus == -1 || km1 < k_minus)) k_minus = km1;
            if (km2 != -1 && (k_minus == -1 || km2 < k_minus)) k_minus = km2;
        }

        if (legendre(3, p) == 1) {
            int64_t s3 = mod_sqrt(3, p);
            int64_t t1 = (2 + s3) % p;
            int64_t t2 = (2 - s3 + p) % p;
            int64_t t3 = (p - 2 + s3) % p;
            int64_t t4 = (p - 2 - s3 + p) % p;

            int64_t kp1 = bsgs_lookup(baby, m, t1, giant, p, 1);
            int64_t kp2 = bsgs_lookup(baby, m, t2, giant, p, 1);
            int64_t km1 = bsgs_lookup(baby, m, t3, giant, p, 1);
            int64_t km2 = bsgs_lookup(baby, m, t4, giant, p, 1);

            if (kp1 != -1 && (k_plus == -1 || kp1 < k_plus)) k_plus = kp1;
            if (kp2 != -1 && (k_plus == -1 || kp2 < k_plus)) k_plus = kp2;
            if (km1 != -1 && (k_minus == -1 || km1 < k_minus)) k_minus = km1;
            if (km2 != -1 && (k_minus == -1 || km2 < k_minus)) k_minus = km2;
        }

        if (k_plus == -1 && k_minus == -1) {
            fprintf(out, "%" PRId64 ",ORBITE_MORTE,%" PRId64 ",-1,-1\n", p, period);
        } else if (k_plus == -1 || k_minus == -1) {
            fprintf(out, "%" PRId64 ",ASYMETRIE,%" PRId64 ",%" PRId64 ",%" PRId64 "\n", p, period, k_plus, k_minus);
        } else {
            if ((k_plus % 2 == 0) && (k_minus % 2 == 0)) {
                fprintf(out, "%" PRId64 ",OBSTRUCTION,%" PRId64 ",%" PRId64 ",%" PRId64 "\n", p, period, k_plus, k_minus);
            } else {
                fprintf(out, "%" PRId64 ",LIBRE,%" PRId64 ",%" PRId64 ",%" PRId64 "\n", p, period, k_plus, k_minus);
            }
        }
    }

    fclose(out);
    free(sieve);
    fprintf(stderr, "Termine.\n");
    return 0;
}