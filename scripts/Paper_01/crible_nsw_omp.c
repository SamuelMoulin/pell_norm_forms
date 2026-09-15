/*
 * crible_nsw_omp.c – Paper 01
 * Computes D_k = P_k^2 - 2 (Pell sequence) for odd k = 3..k_max (+ k=2),
 * performs trial division up to div_limit, then Miller–Rabin PRP test.
 * Outputs a status line for each tested k to stdout.
 * Usage: ./crible_nsw_omp 10000 100000000 > colab_stdout_k10000.log
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <inttypes.h>
#include <errno.h>
#include <string.h>
#include <gmp.h>
#include <omp.h>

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
    uint8_t  *sieve      = NULL;
    uint64_t *primes     = NULL;
    mpz_t    *candidates = NULL;
    int64_t  *k_values   = NULL;
    int64_t  candidate_count = 0;

    mpz_t p_prev, p_curr, p_next, dk;
    mpz_inits(p_prev, p_curr, p_next, dk, NULL);

    /* ----- argument parsing ----- */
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

    /* ----- count odd k to allocate arrays ----- */
    int64_t num_odd = (k_max >= 3) ? ((k_max - 3) / 2 + 1) : 0;
    if (k_max >= 2) num_odd++;   /* include k=2 */
    if (num_odd > 100000000) TRAP_ERROR("too many candidates, reduce k_max");

    /* ----- small prime sieve ----- */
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

    /* ----- allocate candidate arrays ----- */
    candidates = malloc(num_odd * sizeof(mpz_t));
    k_values   = malloc(num_odd * sizeof(int64_t));
    if (!candidates || !k_values) TRAP_ERROR("candidate arrays allocation failed");

    /* ----- Pell iteration: P_0=0, P_1=1 ----- */
    mpz_set_ui(p_prev, 0);
    mpz_set_ui(p_curr, 1);
    int64_t current_k = 1;

    /* advance to k=2 (P_2 = 2) */
    mpz_mul_ui(p_next, p_curr, 2);
    mpz_add(p_next, p_next, p_prev);
    mpz_set(p_prev, p_curr);
    mpz_set(p_curr, p_next);
    current_k = 2;

    /* store k=2 candidate */
    mpz_init(candidates[0]);
    mpz_mul(dk, p_curr, p_curr);
    mpz_sub_ui(candidates[0], dk, 2);
    k_values[0] = 2;
    candidate_count = 1;

    /* continue to k=3 (odd) and fill rest */
    while (current_k < k_max) {
        mpz_mul_ui(p_next, p_curr, 2);
        mpz_add(p_next, p_next, p_prev);
        mpz_set(p_prev, p_curr);
        mpz_set(p_curr, p_next);
        current_k++;

        if (current_k % 2 == 1) {   /* only odd k beyond 2 */
            mpz_init(candidates[candidate_count]);
            mpz_mul(dk, p_curr, p_curr);
            mpz_sub_ui(candidates[candidate_count], dk, 2);
            k_values[candidate_count] = current_k;
            candidate_count++;
        }
    }

    /* ----- parallel PRP check ----- */
    #pragma omp parallel for schedule(dynamic, 1)
    for (int64_t i = 0; i < candidate_count; i++) {
        bool has_small_factor = false;
        uint64_t found_factor = 0;
        bool exact_prime = false;

        /* trial division */
        for (uint64_t p_idx = 0; p_idx < prime_count; p_idx++) {
            uint64_t p = primes[p_idx];
            if (mpz_cmp_ui(candidates[i], p) == 0) {
                exact_prime = true;
                break;
            }
            if (mpz_divisible_ui_p(candidates[i], p)) {
                has_small_factor = true;
                found_factor = p;
                break;
            }
        }

        int probab = 0;
        if (!has_small_factor && !exact_prime) {
            probab = mpz_probab_prime_p(candidates[i], MILLER_RABIN_REPS);
        }

        char status_str[128];
        if (exact_prime || probab > 0) {
            snprintf(status_str, sizeof(status_str), "PRP");
        } else if (has_small_factor) {
            snprintf(status_str, sizeof(status_str), "COMPOSITE (diviseur: %" PRIu64 ")", found_factor);
        } else {
            snprintf(status_str, sizeof(status_str), "COMPOSITE (aucun petit facteur)");
        }

        #pragma omp critical
        {
            printf("%" PRId64 " : %s\n", k_values[i], status_str);
        }
    }

cleanup:
    free(sieve);
    free(primes);
    if (candidates) {
        for (int64_t i = 0; i < candidate_count; i++)
            mpz_clear(candidates[i]);
        free(candidates);
    }
    free(k_values);
    mpz_clears(p_prev, p_curr, p_next, dk, NULL);
    return err_code;
}