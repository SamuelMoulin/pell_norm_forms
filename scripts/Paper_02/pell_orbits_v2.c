/*
 * pell_orbits_v2.c — Reconstructed C/OpenMP source (v2.0.1)
 *
 * Reconstructed to match the CLI (`./pell_orbits_v2 [limit]`), BSGS joint-state
 * classification, and `MAT_±1_±1` output lines recorded in
 * `proof_and_logs/Paper_02/colab_stdout_matrix.log` (single-allocation predecessor
 * to the segmented 10^11 sieve `pell_orbits_v3.c`, checked against `pell_orbits_v3.c`
 * up to 10^7). Intended to reproduce the `MAT_` result lines of that 10^9 log
 * (not re-run at full 10^9 scale; archived log also begins with a `Commands:`/`Results:` header).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <inttypes.h>
#include <errno.h>
#include <omp.h>

volatile int global_abort_flag = 0;

typedef struct {
    uint64_t q;
    uint64_t r;
} euclid_t;

euclid_t div_euclid(uint64_t a, uint64_t b) {
    euclid_t res;
    res.q = a / b;
    res.r = a % b;
    return res;
}

uint64_t isqrt(uint64_t n) {
    if (n == 0) return 0;
    uint64_t x = n;
    uint64_t y = (x + 1) >> 1;
    while (y < x) {
        x = y;
        y = (x + div_euclid(n, x).q) >> 1;
    }
    return x;
}

uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t mod) {
    uint64_t res = 0;
    a = div_euclid(a, mod).r;
    while (b > 0) {
        if (b & 1) {
            res += a;
            if (res >= mod) res -= mod;
        }
        a <<= 1;
        if (a >= mod) a -= mod;
        b >>= 1;
    }
    return res;
}

uint64_t power_mod(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base = div_euclid(base, mod).r;
    while (exp) {
        if (exp & 1) res = mul_mod(res, base, mod);
        base = mul_mod(base, base, mod);
        exp >>= 1;
    }
    return res;
}

int32_t legendre(uint64_t a, uint64_t p) {
    uint64_t res = power_mod(a, (p - 1) >> 1, p);
    if (res == 1) return 1;
    if (res == p - 1) return -1;
    return 0;
}

uint64_t tonelli_shanks(uint64_t n, uint64_t p) {
    if (legendre(n, p) != 1) return 0;
    if ((p & 7) == 7) return power_mod(n, (p + 1) >> 2, p);
    uint64_t q = p - 1;
    uint64_t s = 0;
    while ((q & 1) == 0) { q >>= 1; s++; }
    uint64_t z = 2;
    while (power_mod(z, (p - 1) >> 1, p) != p - 1) z++;
    uint64_t m = s;
    uint64_t c = power_mod(z, q, p);
    uint64_t t = power_mod(n, q, p);
    uint64_t r = power_mod(n, (q + 1) >> 1, p);
    while (t != 0 && t != 1) {
        uint64_t i = 1;
        uint64_t t2 = mul_mod(t, t, p);
        while (t2 != 1) { t2 = mul_mod(t2, t2, p); i++; }
        uint64_t b = c;
        for (uint64_t j = 0; j < m - i - 1; j++) b = mul_mod(b, b, p);
        m = i;
        c = mul_mod(b, b, p);
        t = mul_mod(t, c, p);
        r = mul_mod(r, b, p);
    }
    return r;
}

#define MAX_FACTOR 10000
static int32_t small_primes[MAX_FACTOR];
static int32_t num_small = 0;

void init_small_primes(void) {
    bool is_prime[MAX_FACTOR];
    for (int32_t i = 2; i < MAX_FACTOR; i++) is_prime[i] = true;
    for (int32_t i = 2; i * i < MAX_FACTOR; i++) {
        if (is_prime[i]) {
            for (int32_t j = i * i; j < MAX_FACTOR; j += i) is_prime[j] = false;
        }
    }
    for (int32_t i = 2; i < MAX_FACTOR; i++) {
        if (is_prime[i]) small_primes[num_small++] = i;
    }
}

uint64_t order_of(uint64_t g, uint64_t p) {
    uint64_t n = p - 1;
    uint64_t order = n;
    for (int32_t i = 0; i < num_small; i++) {
        uint64_t q_prime = small_primes[i];
        if (q_prime * q_prime > n) break;
        if (div_euclid(n, q_prime).r == 0) {
            while (div_euclid(order, q_prime).r == 0 && power_mod(g, div_euclid(order, q_prime).q, p) == 1) {
                order = div_euclid(order, q_prime).q;
            }
            while (div_euclid(n, q_prime).r == 0) n = div_euclid(n, q_prime).q;
        }
    }
    uint64_t temp = n;
    for (uint64_t q_prime = 2; q_prime * q_prime <= temp; q_prime++) {
        if (div_euclid(temp, q_prime).r == 0) {
            while (div_euclid(order, q_prime).r == 0 && power_mod(g, div_euclid(order, q_prime).q, p) == 1) {
                order = div_euclid(order, q_prime).q;
            }
            while (div_euclid(temp, q_prime).r == 0) temp = div_euclid(temp, q_prime).q;
        }
    }
    if (temp > 1) {
        if (div_euclid(order, temp).r == 0 && power_mod(g, div_euclid(order, temp).q, p) == 1) {
            order = div_euclid(order, temp).q;
        }
    }
    return order;
}

typedef struct { uint64_t val; uint64_t idx; } entry;

int cmp(const void* a, const void* b) {
    uint64_t va = ((const entry*)a)->val, vb = ((const entry*)b)->val;
    return (va > vb) - (va < vb);
}

int main(int argc, char** argv) {
    int exit_code = EXIT_SUCCESS;
    uint64_t LIMIT = 100000000;

    if (argc > 1) {
        errno = 0;
        char* endptr;
        LIMIT = strtoull(argv[1], &endptr, 10);
        if (errno != 0 || *endptr != '\0' || LIMIT < 2) {
            fprintf(stderr, "ERR_LIMIT\n");
            return EXIT_FAILURE;
        }
    }

    if (LIMIT > 1000000000) {
        fprintf(stderr, "ERR_MEMORY_EXCEED\n");
        return EXIT_FAILURE;
    }

    init_small_primes();
    bool* is_prime = calloc(LIMIT, sizeof(bool));
    if (!is_prime) {
        fprintf(stderr, "ERR_ALLOC_SIEVE\n");
        return EXIT_FAILURE;
    }

    for (uint64_t i = 2; i < LIMIT; i++) is_prime[i] = true;
    for (uint64_t p = 2; p * p < LIMIT; p++) {
        if (is_prime[p]) {
            for (uint64_t i = p * p; i < LIMIT; i += p) is_prime[i] = false;
        }
    }

    uint64_t global_matrix[2][2][4] = {{{0}}};
    uint64_t max_m = isqrt(LIMIT) + 2;

    #pragma omp parallel
    {
        uint64_t local_matrix[2][2][4] = {{{0}}};
        entry* bsgs_table = malloc(max_m * sizeof(entry));

        if (!bsgs_table) {
            #pragma omp atomic write
            global_abort_flag = 1;
        }

        #pragma omp for schedule(dynamic, 1000)
        for (uint64_t p = 5; p < LIMIT; p++) {
            #pragma omp flush(global_abort_flag)
            if (global_abort_flag) continue;

            if (is_prime[p] && ((p & 7) == 1 || (p & 7) == 7)) {
                uint64_t rho = tonelli_shanks(2, p);
                if (rho == 0) {
                    #pragma omp atomic write
                    global_abort_flag = 3;
                    continue;
                }

                uint64_t eps = div_euclid(1 + rho, p).r;
                uint64_t n_ord = order_of(eps, p);
                int32_t L3 = legendre(3, p);
                int32_t L5 = legendre(5, p);

                uint64_t targets[4] = {0};
                if (L3 == 1) {
                    uint64_t s3 = tonelli_shanks(3, p);
                    if (s3 == 0) {
                        #pragma omp atomic write
                        global_abort_flag = 3;
                        continue;
                    }
                    targets[0] = div_euclid(2 + s3, p).r;
                    targets[1] = div_euclid(p - 2 + s3, p).r;
                }
                if (L5 == 1) {
                    uint64_t s5 = tonelli_shanks(5, p);
                    if (s5 == 0) {
                        #pragma omp atomic write
                        global_abort_flag = 3;
                        continue;
                    }
                    targets[2] = div_euclid(2 + s5, p).r;
                    targets[3] = div_euclid(p - 2 + s5, p).r;
                }

                uint64_t m_step = isqrt(n_ord);
                if (m_step * m_step < n_ord) m_step++;

                uint64_t cur = 1;
                for (uint64_t j = 0; j < m_step; j++) {
                    bsgs_table[j].val = cur;
                    bsgs_table[j].idx = j;
                    cur = mul_mod(cur, eps, p);
                }
                qsort(bsgs_table, m_step, sizeof(entry), cmp);

                uint64_t inv_eps = power_mod(eps, n_ord - 1, p);
                uint64_t factor = power_mod(inv_eps, m_step, p);

                bool p_found = false, m_found = false;
                uint64_t k_plus_parity = 0, k_minus_parity = 0;

                for (int32_t i = 0; i < 4; i++) {
                    if (i < 2 && L3 != 1) continue;
                    if (i >= 2 && L5 != 1) continue;

                    uint64_t target = targets[i];
                    if (power_mod(target, n_ord, p) == 1) {
                        uint64_t gamma = target;
                        bool found_target = false;
                        uint64_t k_val = 0;
                        for (uint64_t step = 0; step < m_step; step++) {
                            entry key = {gamma, 0};
                            entry* found = bsearch(&key, bsgs_table, m_step, sizeof(entry), cmp);
                            if (found) {
                                k_val = div_euclid(step * m_step + found->idx, n_ord).r;
                                found_target = true;
                                break;
                            }
                            gamma = mul_mod(gamma, factor, p);
                        }
                        if (found_target) {
                            if (i < 2) {
                                k_plus_parity = k_val & 1;
                                p_found = true;
                            } else {
                                k_minus_parity = k_val & 1;
                                m_found = true;
                            }
                        }
                    }
                }

                int32_t type = 0;
                if (!p_found && !m_found) type = 0;
                else if (p_found ^ m_found) type = 1;
                else if (k_plus_parity == 0 && k_minus_parity == 0) type = 2;
                else type = 3;

                local_matrix[L3 == 1][L5 == 1][type]++;
            }
        }

        if (bsgs_table) free(bsgs_table);

        #pragma omp critical
        {
            for (int32_t i = 0; i < 2; i++)
                for (int32_t j = 0; j < 2; j++)
                    for (int32_t k = 0; k < 4; k++)
                        global_matrix[i][j][k] += local_matrix[i][j][k];
        }
    }

    if (global_abort_flag == 1) {
        fprintf(stderr, "ERR_ALLOC_THREAD_BSGS\n");
        exit_code = EXIT_FAILURE;
    } else if (global_abort_flag == 3) {
        fprintf(stderr, "ERR_TONELLI_SHANKS_ZERO\n");
        exit_code = EXIT_FAILURE;
    } else {
        for (int32_t i = 0; i < 2; i++) {
            for (int32_t j = 0; j < 2; j++) {
                printf("MAT_%d_%d: %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
                       i * 2 - 1, j * 2 - 1, global_matrix[i][j][0], global_matrix[i][j][1],
                       global_matrix[i][j][2], global_matrix[i][j][3]);
            }
        }
    }

    free(is_prime);
    return exit_code;
}
