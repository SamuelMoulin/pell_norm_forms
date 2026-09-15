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
    return (uint64_t)(((__uint128_t)a * (__uint128_t)b) % (__uint128_t)mod);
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

void init_small_primes() {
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
    uint64_t va = ((entry*)a)->val, vb = ((entry*)b)->val;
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

    if (LIMIT > 100000000000ULL) {
        fprintf(stderr, "ERR_MEMORY_EXCEED\n");
        return EXIT_FAILURE;
    }

    /* Optional checkpoint window: argv[2]=seg_start, argv[3]=seg_end (half-open,
       in units of segments). Defaults cover the whole range [0, num_segments).
       Running disjoint windows in separate sessions and summing the four MAT_
       lines elementwise is exactly equivalent to a single full run, because the
       matrix is a pure sum over primes and the segments partition [0, LIMIT). */
    int have_seg_window = 0;
    uint64_t arg_seg_start = 0, arg_seg_end = 0;
    if (argc > 2) {
        errno = 0;
        char* e2;
        arg_seg_start = strtoull(argv[2], &e2, 10);
        if (errno != 0 || *e2 != '\0') {
            fprintf(stderr, "ERR_SEG_START\n");
            return EXIT_FAILURE;
        }
        have_seg_window = 1;
    }
    if (argc > 3) {
        errno = 0;
        char* e3;
        arg_seg_end = strtoull(argv[3], &e3, 10);
        if (errno != 0 || *e3 != '\0') {
            fprintf(stderr, "ERR_SEG_END\n");
            return EXIT_FAILURE;
        }
    }

    init_small_primes();

    uint64_t max_prime = isqrt(LIMIT) + 1;
    uint8_t* base_sieve = calloc((max_prime >> 3) + 1, sizeof(uint8_t));
    if (!base_sieve) {
        fprintf(stderr, "ERR_ALLOC_BASE_SIEVE\n");
        return EXIT_FAILURE;
    }

    for (uint64_t p = 2; p * p <= max_prime; p++) {
        if (!(base_sieve[p >> 3] & (1 << (p & 7)))) {
            for (uint64_t i = p * p; i <= max_prime; i += p) {
                base_sieve[i >> 3] |= (1 << (i & 7));
            }
        }
    }

    uint64_t num_base_primes = 0;
    for (uint64_t p = 2; p <= max_prime; p++) {
        if (!(base_sieve[p >> 3] & (1 << (p & 7)))) num_base_primes++;
    }

    uint64_t* base_primes = malloc(num_base_primes * sizeof(uint64_t));
    if (!base_primes) {
        fprintf(stderr, "ERR_ALLOC_BASE_PRIMES\n");
        free(base_sieve);
        return EXIT_FAILURE;
    }

    uint64_t bp_idx = 0;
    for (uint64_t p = 2; p <= max_prime; p++) {
        if (!(base_sieve[p >> 3] & (1 << (p & 7)))) base_primes[bp_idx++] = p;
    }
    free(base_sieve);

    uint64_t SEGMENT_BYTES = 131072;
    uint64_t SEGMENT_BITS = SEGMENT_BYTES << 3;
    uint64_t num_segments = div_euclid(LIMIT, SEGMENT_BITS).q + (div_euclid(LIMIT, SEGMENT_BITS).r > 0 ? 1 : 0);

    /* Resolve the checkpoint window now that num_segments is known. */
    uint64_t seg_start = 0, seg_end = num_segments;
    if (have_seg_window) {
        seg_start = arg_seg_start;
        seg_end = (argc > 3) ? arg_seg_end : num_segments;
        if (seg_end > num_segments) seg_end = num_segments;
        if (seg_start > seg_end) seg_start = seg_end;
    }
    fprintf(stderr, "SEG_WINDOW start=%" PRIu64 " end=%" PRIu64 " of %" PRIu64 "\n",
            seg_start, seg_end, num_segments);

    uint64_t global_matrix[2][2][4] = {{{0}}};
    uint64_t g_even_path = 0, g_odd_path = 0;
    uint64_t max_m = isqrt(LIMIT) + 2;

    #pragma omp parallel
    {
        uint64_t local_matrix[2][2][4] = {{{0}}};
        uint64_t local_even_path = 0, local_odd_path = 0;
        uint8_t* local_sieve = calloc(SEGMENT_BYTES, sizeof(uint8_t));
        entry* bsgs_table = malloc(max_m * sizeof(entry));
        
        if (!local_sieve || !bsgs_table) {
            #pragma omp atomic write
            global_abort_flag = 1;
        }

        #pragma omp for schedule(dynamic, 1)
        for (uint64_t seg = seg_start; seg < seg_end; seg++) {
            #pragma omp flush(global_abort_flag)
            if (global_abort_flag) continue;

            uint64_t low = seg * SEGMENT_BITS;
            uint64_t high = low + SEGMENT_BITS;
            if (high > LIMIT) high = LIMIT;
            
            for (uint64_t i = 0; i < SEGMENT_BYTES; i++) local_sieve[i] = 0;

            for (uint64_t i = 0; i < num_base_primes; i++) {
                uint64_t p = base_primes[i];
                uint64_t start = p * p;
                if (start < low) {
                    uint64_t rem = div_euclid(low, p).r;
                    start = low;
                    if (rem > 0) start += (p - rem);
                }
                for (uint64_t j = start; j < high; j += p) {
                    uint64_t rel = j - low;
                    local_sieve[rel >> 3] |= (1 << (rel & 7));
                }
            }

            for (uint64_t rel = 0; rel < high - low; rel++) {
                if (!(local_sieve[rel >> 3] & (1 << (rel & 7)))) {
                    uint64_t p = low + rel;
                    if (p < 5) continue;
                    
                    if ((p & 7) == 1 || (p & 7) == 7) {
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

                        bool p_found = false, m_found = false;
                        uint64_t k_plus_parity = 0, k_minus_parity = 0;

                        /* The BSGS below is only ever used to extract k & 1 (the parity
                           of the discrete log of each target, base eps). We only need that
                           bit. If ord(eps) is EVEN, parity == (target^(n_ord/2) != 1) by the
                           Euler criterion -- one exponentiation, O(log p). If ord(eps) is ODD,
                           the parity of the canonical exponent in [0,n_ord) is not a group
                           invariant, so we fall back to BSGS there to reproduce it exactly. */
                        bool odd_order = (n_ord & 1);
                        uint64_t m_step = 0, factor = 0;
                        if (odd_order) {
                            local_odd_path++;
                            m_step = isqrt(n_ord);
                            if (m_step * m_step < n_ord) m_step++;
                            uint64_t cur = 1;
                            for (uint64_t j = 0; j < m_step; j++) {
                                bsgs_table[j].val = cur;
                                bsgs_table[j].idx = j;
                                cur = mul_mod(cur, eps, p);
                            }
                            qsort(bsgs_table, m_step, sizeof(entry), cmp);
                            uint64_t inv_eps = power_mod(eps, n_ord - 1, p);
                            factor = power_mod(inv_eps, m_step, p);
                        } else {
                            local_even_path++;
                        }

                        for(int32_t i_target = 0; i_target < 4; i_target++) {
                            if (i_target < 2 && L3 != 1) continue;
                            if (i_target >= 2 && L5 != 1) continue;

                            uint64_t target = targets[i_target];
                            if (power_mod(target, n_ord, p) == 1) {
                                bool found_target = false;
                                uint64_t parity = 0;
                                if (!odd_order) {
                                    parity = (power_mod(target, n_ord >> 1, p) == 1) ? 0 : 1;
                                    found_target = true;
                                } else {
                                    uint64_t gamma = target;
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
                                    parity = k_val & 1;
                                }
                                if (found_target) {
                                    if (i_target < 2) {
                                        k_plus_parity = parity;
                                        p_found = true;
                                    } else {
                                        k_minus_parity = parity;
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
            }
        }
        
        if (bsgs_table) free(bsgs_table);
        if (local_sieve) free(local_sieve);

        #pragma omp critical
        {
            for(int32_t i = 0; i < 2; i++) 
                for(int32_t j = 0; j < 2; j++) 
                    for(int32_t k = 0; k < 4; k++)
                        global_matrix[i][j][k] += local_matrix[i][j][k];
            g_even_path += local_even_path;
            g_odd_path += local_odd_path;
        }
    }

    free(base_primes);

    if (global_abort_flag == 1) {
        fprintf(stderr, "ERR_ALLOC_THREAD_BSGS\n");
        exit_code = EXIT_FAILURE;
    } else if (global_abort_flag == 3) {
        fprintf(stderr, "ERR_TONELLI_SHANKS_ZERO\n");
        exit_code = EXIT_FAILURE;
    } else {
        for(int32_t i = 0; i < 2; i++) {
            for(int32_t j = 0; j < 2; j++) {
                printf("MAT_%d_%d: %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", 
                       i*2-1, j*2-1, global_matrix[i][j][0], global_matrix[i][j][1], 
                       global_matrix[i][j][2], global_matrix[i][j][3]);
            }
        }
        fprintf(stderr, "PATHS even(fast)=%" PRIu64 " odd(bsgs)=%" PRIu64 "\n", g_even_path, g_odd_path);
    }
    
    return exit_code;
}