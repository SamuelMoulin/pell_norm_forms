/*
 * generateur_diviseurs.c – Paper 01
 * Computes D_k = P_k^2 - 2 (Pell sequence) for k = 2 .. k_max,
 * attempts to find a small prime divisor ≤ 100 000, prints status to stdout.
 * Usage: ./generateur_diviseurs 10000 > Dk_composites_10k.txt
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <inttypes.h>
#include <errno.h>
#include <gmp.h>

#define SMALL_PRIME_LIMIT 100000UL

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
    mpz_t    p_prev, p_curr, p_next, dk, temp;
    mpz_inits(p_prev, p_curr, p_next, dk, temp, NULL);

    if (argc != 2) {
        fprintf(stderr, "Usage: %s <k_max>\n", argv[0]);
        TRAP_ERROR("invalid number of arguments");
    }

    errno = 0;
    char *endptr = NULL;
    int64_t k_max = strtoll(argv[1], &endptr, 10);
    if (errno != 0 || *endptr != '\0' || k_max < 2) {
        fprintf(stderr, "k_max must be an integer >= 2\n");
        TRAP_ERROR("invalid k_max argument");
    }

    /* Eratosthenes sieve up to SMALL_PRIME_LIMIT */
    sieve = calloc((SMALL_PRIME_LIMIT / 8) + 1, sizeof(uint8_t));
    if (!sieve) TRAP_ERROR("sieve allocation failed");

    mark_composite(sieve, 0);
    mark_composite(sieve, 1);
    for (uint64_t i = 2; i * i <= SMALL_PRIME_LIMIT; i++) {
        if (!is_composite(sieve, i)) {
            for (uint64_t j = i * i; j <= SMALL_PRIME_LIMIT; j += i)
                mark_composite(sieve, j);
        }
    }

    uint64_t prime_count = 0;
    for (uint64_t i = 2; i <= SMALL_PRIME_LIMIT; i++)
        if (!is_composite(sieve, i)) prime_count++;

    primes = malloc(prime_count * sizeof(uint64_t));
    if (!primes) TRAP_ERROR("primes array allocation failed");

    uint64_t idx = 0;
    for (uint64_t i = 2; i <= SMALL_PRIME_LIMIT; i++)
        if (!is_composite(sieve, i)) primes[idx++] = i;

    /* stdout header */
    if (printf("Indice k | Statut | Facteur partiel\n") < 0)
        TRAP_ERROR("stdout write error");
    if (printf("--------------------------------------------------\n") < 0)
        TRAP_ERROR("stdout write error");

    /* Pell sequence: P_0 = 0, P_1 = 1, P_{k} = 2 P_{k-1} + P_{k-2} */
    mpz_set_ui(p_prev, 0);
    mpz_set_ui(p_curr, 1);
    int64_t current_k = 1;

    /* advance to k=2 */
    mpz_mul_ui(p_next, p_curr, 2);
    mpz_add(p_next, p_next, p_prev);
    mpz_set(p_prev, p_curr);
    mpz_set(p_curr, p_next);
    current_k = 2;

    while (current_k <= k_max) {
        mpz_mul(dk, p_curr, p_curr);
        mpz_sub_ui(dk, dk, 2);

        uint64_t found_factor = 0;
        for (uint64_t i = 0; i < prime_count; i++) {
            uint64_t p = primes[i];
            if (mpz_cmp_ui(dk, p) == 0) continue;  /* skip self */
            if (mpz_divisible_ui_p(dk, p)) {
                found_factor = p;
                break;
            }
        }

        int ret = 0;
        if (found_factor > 0) {
            ret = printf("%" PRId64 " : COMPOSITE (diviseur trouvé : %" PRIu64 ")\n",
                         current_k, found_factor);
        } else {
            ret = printf("%" PRId64 " : CANDIDAT_PRP\n", current_k);
        }
        if (ret < 0) TRAP_ERROR("stdout write error");

        /* compute next Pell number */
        mpz_mul_ui(p_next, p_curr, 2);
        mpz_add(p_next, p_next, p_prev);
        mpz_set(p_prev, p_curr);
        mpz_set(p_curr, p_next);
        current_k++;
    }

cleanup:
    free(sieve);
    free(primes);
    mpz_clears(p_prev, p_curr, p_next, dk, temp, NULL);
    return err_code;
}