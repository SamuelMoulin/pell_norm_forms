/*
 * crible_nsw.c – Paper 01
 * Computes D_k = P_k^2 - 2 (Pell sequence) for odd k = 3..k_max (+ k=2).
 * Sequential baseline: performs trial division up to div_limit on the fly, 
 * then Miller-Rabin. Minimal memory footprint.
 * Usage: ./crible_nsw 10000 100000000 > colab_stdout_k10000_seq.log
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <inttypes.h>
#include <errno.h>
#include <gmp.h>

#define MILLER_RABIN_REPS 50

#define TRAP_ERROR(msg) do { \
    fprintf(stderr, "FATAL: %s\n", msg); \
    err_code = EXIT_FAILURE; \
    goto cleanup; \
} while(0)

static inline bool is_composite(const uint8_t *sieve, uint64_t n) {
    return (sieve[n / 8] >> (n % 8)) & 1;
}

static inline void mark_composite(uint8_t *sieve, uint64_t n) {
    sieve[n / 8] |= (uint8_t)(1u << (n % 8));
}

int main(int argc, char **argv) {
    int err_code = EXIT_SUCCESS;
    uint8_t  *sieve  = NULL;
    uint64_t *primes = NULL;
    mpz_t p_prev, p_curr, p_next, dk;
    
    mpz_inits(p_prev, p_curr, p_next, dk, NULL);

    if (argc != 3) {
        fprintf(stderr, "Usage: %s <k_max> <div_limit>\n", argv[0]);
        TRAP_ERROR("invalid number of arguments");
    }

    errno = 0;
    char *endptr = NULL;
    int64_t k_max = strtoll(argv[1], &endptr, 10);
    if (errno != 0 || *endptr != '\0' || k_max < 2) {
        fprintf(stderr, "k_max must be an integer >= 2\n");
        TRAP_ERROR("invalid k_max argument");
    }

    errno = 0;
    uint64_t div_limit = strtoull(argv[2], &endptr, 10);
    if (errno != 0 || *endptr != '\0' || div_limit < 2) {
        fprintf(stderr, "div_limit must be an integer >= 2\n");
        TRAP_ERROR("invalid div_limit argument");
    }

    /* Small prime sieve */
    sieve = calloc((div_limit / 8) + 1, sizeof(uint8_t));
    if (!sieve) TRAP_ERROR("sieve allocation failed");

    mark_composite(sieve, 0);
    mark_composite(sieve, 1);
    for (uint64_t i = 2; i * i <= div_limit; i++) {
        if (!is_composite(sieve, i)) {
            for (uint64_t j = i * i; j <= div_limit; j += i)
                mark_composite(sieve, j);
        }
    }

    uint64_t prime_count = 0;
    for (uint64_t i = 2; i <= div_limit; i++)
        if (!is_composite(sieve, i)) prime_count++;

    primes = malloc(prime_count * sizeof(uint64_t));
    if (!primes) TRAP_ERROR("primes array allocation failed");

    uint64_t idx = 0;
    for (uint64_t i = 2; i <= div_limit; i++)
        if (!is_composite(sieve, i)) primes[idx++] = i;

    free(sieve);
    sieve = NULL;

    /* Pell iteration: P_0=0, P_1=1 */
    mpz_set_ui(p_prev, 0);
    mpz_set_ui(p_curr, 1);
    int64_t current_k = 1;

    while (current_k < k_max) {
        /* Advance to next Pell number */
        mpz_mul_ui(p_next, p_curr, 2);
        mpz_add(p_next, p_next, p_prev);
        mpz_set(p_prev, p_curr);
        mpz_set(p_curr, p_next);
        current_k++;

        /* Process only k=2 and odd k */
        if (current_k == 2 || current_k % 2 == 1) {
            mpz_mul(dk, p_curr, p_curr);
            mpz_sub_ui(dk, dk, 2);

            bool has_small_factor = false;
            uint64_t found_factor = 0;
            bool exact_prime = false;

            /* Trial division */
            for (uint64_t p_idx = 0; p_idx < prime_count; p_idx++) {
                uint64_t p = primes[p_idx];
                if (mpz_cmp_ui(dk, p) == 0) {
                    exact_prime = true;
                    break;
                }
                if (mpz_divisible_ui_p(dk, p)) {
                    has_small_factor = true;
                    found_factor = p;
                    break;
                }
            }

            int probab = 0;
            if (!has_small_factor && !exact_prime) {
                probab = mpz_probab_prime_p(dk, MILLER_RABIN_REPS);
            }

            if (exact_prime || probab > 0) {
                printf("%" PRId64 " : PRP\n", current_k);
            } else if (has_small_factor) {
                printf("%" PRId64 " : COMPOSITE (diviseur: %" PRIu64 ")\n", current_k, found_factor);
            } else {
                printf("%" PRId64 " : COMPOSITE (aucun petit facteur)\n", current_k);
            }
        }
    }

cleanup:
    free(sieve);
    free(primes);
    mpz_clears(p_prev, p_curr, p_next, dk, NULL);
    return err_code;
}