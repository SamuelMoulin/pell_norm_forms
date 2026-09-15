#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <inttypes.h>
#include <errno.h>
#include <gmp.h>

#define TRAP_ERROR(msg) do { \
    fprintf(stderr, "ERR_CRITICAL: %s\n", msg); \
    err_code = EXIT_FAILURE; \
    goto cleanup; \
} while(0)

int main(int argc, char** argv) {
    int err_code = EXIT_SUCCESS;
    uint8_t* sieve = NULL;
    uint64_t* primes = NULL;
    FILE* f = NULL;

    mpz_t h_prev, h_curr, h_next, dk, temp;
    mpz_inits(h_prev, h_curr, h_next, dk, temp, NULL);

    if (argc != 2) TRAP_ERROR("ERR_ARGS");
    
    errno = 0;
    char* endptr;
    int64_t k_max = strtoll(argv[1], &endptr, 10);
    if (errno != 0 || *endptr != '\0' || k_max < 3) TRAP_ERROR("ERR_KMAX");

    if (k_max > INT64_MAX - 2) TRAP_ERROR("ERR_OVERFLOW_RISK");

    uint64_t limit = 100000;
    sieve = calloc((limit / 8) + 1, sizeof(uint8_t));
    if (!sieve) TRAP_ERROR("ERR_ALLOC_SIEVE");

    for (uint64_t i = 2; i * i <= limit; i++) {
        if (!(sieve[i / 8] & (1 << (i % 8)))) {
            for (uint64_t j = i * i; j <= limit; j += i) sieve[j / 8] |= (1 << (j % 8));
        }
    }

    uint64_t prime_count = 0;
    for (uint64_t i = 2; i <= limit; i++) {
        if (!(sieve[i / 8] & (1 << (i % 8)))) prime_count++;
    }

    primes = malloc(prime_count * sizeof(uint64_t));
    if (!primes) TRAP_ERROR("ERR_ALLOC_PRIMES");

    uint64_t idx = 0;
    for (uint64_t i = 2; i <= limit; i++) {
        if (!(sieve[i / 8] & (1 << (i % 8)))) primes[idx++] = i;
    }

    f = fopen("Dk_composites_10k.txt", "w");
    if (!f) TRAP_ERROR("ERR_FILE_OPEN");

    if (fprintf(f, "Indice k | Statut | Facteur partiel\n") < 0) TRAP_ERROR("ERR_FILE_WRITE");
    if (fprintf(f, "--------------------------------------------------\n") < 0) TRAP_ERROR("ERR_FILE_WRITE");

    mpz_set_ui(h_prev, 1);
    mpz_set_ui(h_curr, 7);

    int64_t k = 3;

    while (k <= k_max) {
        mpz_mul(temp, h_curr, h_curr);
        mpz_sub_ui(temp, temp, 3);
        mpz_divexact_ui(dk, temp, 2);

        uint64_t factor = 0;
        for (uint64_t i = 0; i < prime_count; i++) {
            if (mpz_divisible_ui_p(dk, primes[i])) {
                factor = primes[i];
                break;
            }
        }

        int write_res = 0;
        if (factor > 0) {
            write_res = fprintf(f, "%" PRId64 " : COMPOSITE (diviseur trouvé : %" PRIu64 ")\n", k, factor);
        } else {
            int probab = mpz_probab_prime_p(dk, 50);
            if (probab > 0) {
                write_res = fprintf(f, "%" PRId64 " : PREMIER_OU_PRP\n", k);
            } else {
                write_res = fprintf(f, "%" PRId64 " : COMPOSITE (crible externe)\n", k);
            }
        }

        if (write_res < 0) TRAP_ERROR("ERR_FILE_WRITE");

        mpz_mul_ui(h_next, h_curr, 6);
        mpz_sub(h_next, h_next, h_prev);
        mpz_set(h_prev, h_curr);
        mpz_set(h_curr, h_next);
        k += 2;
    }

cleanup:
    if (sieve) free(sieve);
    if (primes) free(primes);
    if (f) fclose(f);
    mpz_clears(h_prev, h_curr, h_next, dk, temp, NULL);
    return err_code;
}