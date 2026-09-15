/*
 * pell_lemma.c – Paper 01
 *
 * Structural sanity checks for Pell norm forms.
 * Classifies primes p ≡ ±1 (mod 8) up to a given limit according to the
 * solvability of certain Pell‑related congruences modulo p, and prints a
 * cross‑tabulation of Legendre symbols (3/p) and (5/p) against four orbital
 * types.
 *
 * Compilation (see README):
 *   gcc -O3 -march=native -Wall -Wextra -Werror pell_lemma.c -o pell_lemma
 *   (add -fopenmp for parallelism)
 *
 * Usage:
 *   ./pell_lemma [limit]
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <inttypes.h>
#ifdef _OPENMP
#include <omp.h>
#endif

/* ------------------------------------------------------------------------- */
/* Default upper bound for prime enumeration                                  */
/* ------------------------------------------------------------------------- */
static uint64_t LIMIT = 100000000;

/* ------------------------------------------------------------------------- */
/* Small prime list for factoring (p-1) inside order_of()                     */
/* ------------------------------------------------------------------------- */
#define MAX_SMALL_PRIME 10000
static int small_primes[MAX_SMALL_PRIME];
static int num_small = 0;

/* ------------------------------------------------------------------------- */
/* Integer square root (floor)                                                */
/* ------------------------------------------------------------------------- */
static uint64_t isqrt(uint64_t n) {
    if (n == 0) return 0;
    uint64_t x = n;
    uint64_t y = (x + 1) / 2;
    while (y < x) {
        x = y;
        y = (x + n / x) / 2;
    }
    return x;
}

/* ------------------------------------------------------------------------- */
/* Modular arithmetic helpers (using __int128)                                */
/* ------------------------------------------------------------------------- */
static inline uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t mod) {
    return (uint64_t)(((__int128)a * b) % mod);
}

static uint64_t power_mod(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp) {
        if (exp & 1) res = mul_mod(res, base, mod);
        base = mul_mod(base, base, mod);
        exp >>= 1;
    }
    return res;
}

/* ------------------------------------------------------------------------- */
/* Legendre symbol (a/p) – returns 1, -1, or 0                                */
/* ------------------------------------------------------------------------- */
static int legendre(uint64_t a, uint64_t p) {
    uint64_t res = power_mod(a, (p - 1) / 2, p);
    if (res == 1) return 1;
    if (res == p - 1) return -1;
    return 0;
}

/* ------------------------------------------------------------------------- */
/* Tonelli–Shanks: square root of n modulo p                                  */
/* ------------------------------------------------------------------------- */
static uint64_t tonelli_shanks(uint64_t n, uint64_t p) {
    if (p % 8 == 7) {
        return power_mod(n, (p + 1) / 4, p);
    }
    uint64_t q = p - 1;
    uint64_t s = 0;
    while ((q & 1) == 0) {
        q >>= 1;
        s++;
    }
    uint64_t z = 2;
    while (power_mod(z, (p - 1) / 2, p) != p - 1) z++;
    uint64_t m = s;
    uint64_t c = power_mod(z, q, p);
    uint64_t t = power_mod(n, q, p);
    uint64_t r = power_mod(n, (q + 1) / 2, p);
    while (t != 0 && t != 1) {
        uint64_t i = 1;
        uint64_t t2 = mul_mod(t, t, p);
        while (t2 != 1) {
            t2 = mul_mod(t2, t2, p);
            i++;
        }
        uint64_t b = c;
        for (uint64_t j = 0; j < m - i - 1; j++) {
            b = mul_mod(b, b, p);
        }
        m = i;
        c = mul_mod(b, b, p);
        t = mul_mod(t, c, p);
        r = mul_mod(r, b, p);
    }
    return r;
}

/* ------------------------------------------------------------------------- */
/* Initialize list of small primes (for factoring p-1)                        */
/* ------------------------------------------------------------------------- */
static void init_small_primes(void) {
    bool *is_prime_small = (bool *)calloc(MAX_SMALL_PRIME, sizeof(bool));
    if (!is_prime_small) {
        fprintf(stderr, "Failed to allocate small prime sieve.\n");
        exit(EXIT_FAILURE);
    }
    for (int i = 2; i < MAX_SMALL_PRIME; i++) is_prime_small[i] = true;
    for (int i = 2; i * i < MAX_SMALL_PRIME; i++) {
        if (is_prime_small[i]) {
            for (int j = i * i; j < MAX_SMALL_PRIME; j += i) {
                is_prime_small[j] = false;
            }
        }
    }
    for (int i = 2; i < MAX_SMALL_PRIME; i++) {
        if (is_prime_small[i]) {
            small_primes[num_small++] = i;
        }
    }
    free(is_prime_small);
}

/* ------------------------------------------------------------------------- */
/* Compute multiplicative order of g modulo p                                 */
/* ------------------------------------------------------------------------- */
static uint64_t order_of(uint64_t g, uint64_t p) {
    uint64_t n = p - 1;
    uint64_t order = n;
    /* small primes */
    for (int i = 0; i < num_small; i++) {
        uint64_t q = small_primes[i];
        if (q * q > n) break;
        if (n % q == 0) {
            while (order % q == 0 && power_mod(g, order / q, p) == 1) {
                order /= q;
            }
            while (n % q == 0) n /= q;
        }
    }
    /* remaining large factors */
    uint64_t temp = n;
    for (uint64_t q = 2; q * q <= temp; q++) {
        if (temp % q == 0) {
            while (order % q == 0 && power_mod(g, order / q, p) == 1) {
                order /= q;
            }
            while (temp % q == 0) temp /= q;
        }
    }
    if (temp > 1) {
        if (order % temp == 0 && power_mod(g, order / temp, p) == 1) {
            order /= temp;
        }
    }
    return order;
}

/* ------------------------------------------------------------------------- */
/* Baby‑step giant‑step discrete logarithm in a cyclic group of known order n */
/* ------------------------------------------------------------------------- */
typedef struct {
    uint64_t val;
    uint64_t idx;
} entry;

static int cmp_entry(const void *a, const void *b) {
    uint64_t va = ((entry *)a)->val;
    uint64_t vb = ((entry *)b)->val;
    return (va > vb) - (va < vb);
}

static uint64_t bsgs(uint64_t g, uint64_t target, uint64_t p, uint64_t n) {
    if (target == 1) return 0;
    uint64_t m = isqrt(n);
    if (m * m < n) m++;
    entry *table = (entry *)malloc((m + 1) * sizeof(entry));
    if (!table) {
        fprintf(stderr, "BSGS table allocation failed.\n");
        exit(EXIT_FAILURE);
    }
    uint64_t cur = 1;
    for (uint64_t j = 0; j < m; j++) {
        table[j].val = cur;
        table[j].idx = j;
        cur = mul_mod(cur, g, p);
    }
    qsort(table, m, sizeof(entry), cmp_entry);
    uint64_t inv_g = power_mod(g, n - 1, p);
    uint64_t factor = power_mod(inv_g, m, p);
    uint64_t gamma = target;
    for (uint64_t i = 0; i < m; i++) {
        entry key = {gamma, 0};
        entry *found = (entry *)bsearch(&key, table, m, sizeof(entry), cmp_entry);
        if (found) {
            uint64_t k = i * m + found->idx;
            free(table);
            return k % n;
        }
        gamma = mul_mod(gamma, factor, p);
    }
    free(table);
    return 0;
}

/* ------------------------------------------------------------------------- */
/* Classify the orbit of Pell numbers modulo p                               */
/* Returns an integer 0..3 representing the type.                             */
/* ------------------------------------------------------------------------- */
static int classify_orbit(uint64_t p) {
    int L3 = legendre(3, p);
    int L5 = legendre(5, p);

    if (L3 == -1 && L5 == -1) {
        return 0;
    }

    uint64_t root2 = tonelli_shanks(2, p);
    if (root2 == 0) {
        fprintf(stderr, "Error: 2 is not a quadratic residue modulo %" PRIu64 "\n", p);
        exit(EXIT_FAILURE);
    }

    uint64_t eps = (1 + root2) % p;
    uint64_t n = order_of(eps, p);

    uint64_t k_plus  = UINT64_MAX;
    uint64_t k_minus = UINT64_MAX;

    if (L3 == 1) {
        uint64_t s3 = tonelli_shanks(3, p);
        uint64_t targets[4] = {
            (2 + s3) % p,
            (p + 2 - s3) % p,
            (p - 2 + s3) % p,
            (p + p - 2 - s3) % p
        };
        int signs[4] = {1, 1, -1, -1};
        for (int i = 0; i < 4; i++) {
            if (power_mod(targets[i], n, p) != 1) continue;
            uint64_t k = bsgs(eps, targets[i], p, n);
            if (k == 0 && targets[i] != 1) continue;
            if ((k % 2) != 1) {
                if ((n % 2 == 1) && ((k + n) % 2 == 1)) {
                    k = k + n;
                } else {
                    continue;
                }
            }
            if (signs[i] == 1) {
                if (k < k_plus) k_plus = k;
            } else {
                if (k < k_minus) k_minus = k;
            }
        }
    }

    if (L5 == 1) {
        uint64_t s5 = tonelli_shanks(5, p);
        uint64_t targets[4] = {
            (2 + s5) % p,
            (p + 2 - s5) % p,
            (p - 2 + s5) % p,
            (p + p - 2 - s5) % p
        };
        int signs[4] = {1, 1, -1, -1};
        for (int i = 0; i < 4; i++) {
            if (power_mod(targets[i], n, p) != 1) continue;
            uint64_t k = bsgs(eps, targets[i], p, n);
            if (k == 0 && targets[i] != 1) continue;
            if ((k % 2) != 0) {
                if ((n % 2 == 1) && ((k + n) % 2 == 0)) {
                    k = k + n;
                } else {
                    continue;
                }
            }
            if (signs[i] == 1) {
                if (k < k_plus) k_plus = k;
            } else {
                if (k < k_minus) k_minus = k;
            }
        }
    }

    bool p_found = (k_plus != UINT64_MAX);
    bool m_found = (k_minus != UINT64_MAX);

    if (!p_found && !m_found) return 0;
    if (p_found ^ m_found) return 1;
    if ((k_plus % 2 == 0) && (k_minus % 2 == 0)) return 2;
    return 3;
}

/* ------------------------------------------------------------------------- */
/* main                                                                       */
/* ------------------------------------------------------------------------- */
int main(int argc, char **argv) {
    if (argc > 1) {
        char *end;
        LIMIT = strtoull(argv[1], &end, 10);
        if (*end != '\0' || LIMIT == 0) {
            fprintf(stderr, "Invalid limit argument. Usage: %s [limit]\n", argv[0]);
            return EXIT_FAILURE;
        }
    }

    init_small_primes();

    /* Sieve primes up to LIMIT */
    bool *is_prime = (bool *)calloc(LIMIT, sizeof(bool));
    if (!is_prime) {
        fprintf(stderr, "Failed to allocate prime sieve of size %" PRIu64 "\n", LIMIT);
        return EXIT_FAILURE;
    }
    for (uint64_t i = 2; i < LIMIT; i++) is_prime[i] = true;
    for (uint64_t p = 2; p * p < LIMIT; p++) {
        if (is_prime[p]) {
            for (uint64_t i = p * p; i < LIMIT; i += p) {
                is_prime[i] = false;
            }
        }
    }

    /* Tally matrix: Legendre(3/p) x Legendre(5/p) x orbit type (0..3) */
    uint64_t global_matrix[2][2][4] = {{{0}}};

#ifdef _OPENMP
    #pragma omp parallel
    {
        uint64_t local_matrix[2][2][4] = {{{0}}};

        #pragma omp for schedule(dynamic, 1000)
        for (uint64_t p = 5; p < LIMIT; p++) {
            if (is_prime[p] && (p % 8 == 1 || p % 8 == 7)) {
                int type = classify_orbit(p);
                int l3_idx = (legendre(3, p) == 1) ? 1 : 0;
                int l5_idx = (legendre(5, p) == 1) ? 1 : 0;
                local_matrix[l3_idx][l5_idx][type]++;
            }
        }

        #pragma omp critical
        {
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++)
                    for (int k = 0; k < 4; k++)
                        global_matrix[i][j][k] += local_matrix[i][j][k];
        }
    }
#else
    /* Sequential fallback */
    for (uint64_t p = 5; p < LIMIT; p++) {
        if (is_prime[p] && (p % 8 == 1 || p % 8 == 7)) {
            int type = classify_orbit(p);
            int l3_idx = (legendre(3, p) == 1) ? 1 : 0;
            int l5_idx = (legendre(5, p) == 1) ? 1 : 0;
            global_matrix[l3_idx][l5_idx][type]++;
        }
    }
#endif

    /* Output */
    printf("=== LEGENDRE MATRIX (3/p) , (5/p) ===\n");
    printf("(-1, -1) : I=%" PRIu64 "  II=%" PRIu64 "  III=%" PRIu64 "  IV=%" PRIu64 "\n",
           global_matrix[0][0][0], global_matrix[0][0][1],
           global_matrix[0][0][2], global_matrix[0][0][3]);
    printf("( 1, -1) : I=%" PRIu64 "  II=%" PRIu64 "  III=%" PRIu64 "  IV=%" PRIu64 "\n",
           global_matrix[1][0][0], global_matrix[1][0][1],
           global_matrix[1][0][2], global_matrix[1][0][3]);
    printf("(-1,  1) : I=%" PRIu64 "  II=%" PRIu64 "  III=%" PRIu64 "  IV=%" PRIu64 "\n",
           global_matrix[0][1][0], global_matrix[0][1][1],
           global_matrix[0][1][2], global_matrix[0][1][3]);
    printf("( 1,  1) : I=%" PRIu64 "  II=%" PRIu64 "  III=%" PRIu64 "  IV=%" PRIu64 "\n",
           global_matrix[1][1][0], global_matrix[1][1][1],
           global_matrix[1][1][2], global_matrix[1][1][3]);

    free(is_prime);
    return EXIT_SUCCESS;
}