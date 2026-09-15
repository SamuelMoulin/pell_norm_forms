#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <errno.h>
#include <inttypes.h>
#include <gmp.h>
#include <omp.h>

#define TRAP_ERROR(msg) do { \
    fprintf(stderr, "ERR_CRITICAL: %s\n", msg); \
    err_code = EXIT_FAILURE; \
    goto cleanup; \
} while(0)

int main(int argc, char** argv) {
    int err_code = EXIT_SUCCESS;
    uint8_t* sieve = NULL;
    uint64_t* primes = NULL;
    mpz_t* candidates = NULL;
    int64_t* k_values = NULL;
    int64_t init_count = 0;
    bool gmp_temp_inited = false;
    
    mpz_t h_prev, h_curr, h_next, temp;

    if (argc != 3) TRAP_ERROR("ERR_ARGS");

    errno = 0;
    char* endptr;
    int64_t k_max = strtoll(argv[1], &endptr, 10);
    if (errno != 0 || *endptr != '\0' || k_max < 3) TRAP_ERROR("ERR_KMAX");

    if (k_max > INT64_MAX - 2) TRAP_ERROR("ERR_OVERFLOW_RISK");

    uint64_t div_limit = strtoull(argv[2], &endptr, 10);
    if (errno != 0 || *endptr != '\0' || div_limit < 2) TRAP_ERROR("ERR_DIVLIMIT");

    int64_t num_candidates = (k_max - 3) / 2 + 1;
    if (num_candidates > 100000000) TRAP_ERROR("ERR_MEMORY_EXCEED");

    sieve = calloc((div_limit / 8) + 1, sizeof(uint8_t));
    if (!sieve) TRAP_ERROR("ERR_ALLOC_SIEVE");

    for (uint64_t i = 2; i * i <= div_limit; i++) {
        if (!(sieve[i / 8] & (1 << (i % 8)))) {
            for (uint64_t j = i * i; j <= div_limit; j += i) {
                sieve[j / 8] |= (1 << (j % 8));
            }
        }
    }

    uint64_t prime_count = 0;
    for (uint64_t i = 2; i <= div_limit; i++) {
        if (!(sieve[i / 8] & (1 << (i % 8)))) {
            prime_count++;
        }
    }

    primes = malloc(prime_count * sizeof(uint64_t));
    if (!primes) TRAP_ERROR("ERR_ALLOC_PRIMES");

    uint64_t idx = 0;
    for (uint64_t i = 2; i <= div_limit; i++) {
        if (!(sieve[i / 8] & (1 << (i % 8)))) {
            primes[idx++] = i;
        }
    }
    free(sieve);
    sieve = NULL;

    candidates = malloc(num_candidates * sizeof(mpz_t));
    k_values = malloc(num_candidates * sizeof(int64_t));
    
    if (!candidates || !k_values) TRAP_ERROR("ERR_ALLOC_CANDIDATES");

    mpz_inits(h_prev, h_curr, h_next, temp, NULL);
    gmp_temp_inited = true;
    mpz_set_ui(h_prev, 1);
    mpz_set_ui(h_curr, 7);

    int64_t k = 3;

    while (k <= k_max) {
        mpz_init(candidates[init_count]);
        mpz_mul(temp, h_curr, h_curr);
        mpz_sub_ui(temp, temp, 3);
        mpz_divexact_ui(candidates[init_count], temp, 2);
        k_values[init_count] = k;
        init_count++;

        mpz_mul_ui(h_next, h_curr, 6);
        mpz_sub(h_next, h_next, h_prev);
        mpz_set(h_prev, h_curr);
        mpz_set(h_curr, h_next);
        k += 2;
    }

    mpz_clears(h_prev, h_curr, h_next, temp, NULL);
    gmp_temp_inited = false;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int64_t i = 0; i < num_candidates; i++) {
        bool is_composite = false;
        bool exact_match = false;

        for (uint64_t p_idx = 0; p_idx < prime_count; p_idx++) {
            if (mpz_cmp_ui(candidates[i], primes[p_idx]) == 0) {
                exact_match = true;
                break;
            }
            if (mpz_divisible_ui_p(candidates[i], primes[p_idx])) {
                is_composite = true;
                break;
            }
        }

        if (!is_composite) {
            int probab_prime = exact_match ? 1 : mpz_probab_prime_p(candidates[i], 50);
            if (probab_prime > 0) {
                #pragma omp critical
                {
                    printf("%" PRId64 "\n", k_values[i]);
                }
            }
        }
    }

cleanup:
    if (sieve) free(sieve);
    if (primes) free(primes);
    
    if (candidates) {
        for (int64_t i = 0; i < init_count; i++) {
            mpz_clear(candidates[i]);
        }
        free(candidates);
    }
    if (k_values) free(k_values);
    if (gmp_temp_inited) mpz_clears(h_prev, h_curr, h_next, temp, NULL);

    return err_code;
}