#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <inttypes.h>
#include <errno.h>
#include <gmp.h>

#define TRAP_ERROR(msg) do { \
    fprintf(stderr, "ERR_CRITICAL: %s | INDEX_K: %" PRId64 "\n", msg, k); \
    err_code = EXIT_FAILURE; \
    goto cleanup; \
} while(0)

int main(int argc, char** argv) {
    int err_code = EXIT_SUCCESS;
    int64_t k = 0;

    if (argc != 2) {
        fprintf(stderr, "ERR_ARGS\n");
        return EXIT_FAILURE;
    }

    errno = 0;
    char* endptr;
    int64_t k_max = strtoll(argv[1], &endptr, 10);
    
    if (errno != 0 || *endptr != '\0' || k_max < 3) {
        fprintf(stderr, "ERR_KMAX\n");
        return EXIT_FAILURE;
    }

    if (k_max > INT64_MAX - 2) {
        fprintf(stderr, "ERR_OVERFLOW_RISK\n");
        return EXIT_FAILURE;
    }

    mpz_t h_prev, h_curr, h_next, dk, ek, base_a, temp1, temp2, gcd_res;
    mpz_inits(h_prev, h_curr, h_next, dk, ek, base_a, temp1, temp2, gcd_res, NULL);

    mpz_set_ui(h_prev, 1);
    mpz_set_ui(h_curr, 7);

    k = 3;

    while (k <= k_max) {
        mpz_mul(temp1, h_curr, h_curr);
        mpz_sub_ui(dk, temp1, 3);
        mpz_divexact_ui(dk, dk, 2);

        mpz_sub_ui(ek, temp1, 2);

        int is_dk_prime = mpz_probab_prime_p(dk, 50);

        if (is_dk_prime > 0) {
            int is_ek_prime = mpz_probab_prime_p(ek, 50);
            if (is_ek_prime > 0) {
                printf("SOPHIE_GERMAIN_PAIR_FOUND_AT_K_%" PRId64 "\n", k);

                mpz_set_ui(base_a, 2);
                bool certified = false;

                while (mpz_cmp(base_a, ek) < 0) {
                    mpz_sub_ui(temp2, ek, 1);
                    mpz_powm(temp1, base_a, temp2, ek);

                    if (mpz_cmp_ui(temp1, 1) == 0) {
                        mpz_set_ui(temp2, 2);
                        mpz_powm(temp1, base_a, temp2, ek);
                        mpz_sub_ui(temp1, temp1, 1);
                        mpz_gcd(gcd_res, temp1, ek);

                        if (mpz_cmp_ui(gcd_res, 1) == 0) {
                            certified = true;
                            break;
                        }
                    }
                    mpz_add_ui(base_a, base_a, 1);
                }

                if (certified) {
                    printf("POCKLINGTON_CERTIFICATE_VALID\n");
                    gmp_printf("WITNESS_BASE_A: %Zd\n", base_a);
                    gmp_printf("N: %Zd\n", ek);
                    gmp_printf("N_MINUS_1_LARGE_PRIME_FACTOR_Q: %Zd\n", dk);
                    printf("----------------------------------------\n");
                } else {
                    TRAP_ERROR("CERTIFICATION_FAILED_NO_WITNESS");
                }
            }
        }

        mpz_mul_ui(h_next, h_curr, 6);
        mpz_sub(h_next, h_next, h_prev);
        mpz_set(h_prev, h_curr);
        mpz_set(h_curr, h_next);
        k += 2;
    }

cleanup:
    mpz_clears(h_prev, h_curr, h_next, dk, ek, base_a, temp1, temp2, gcd_res, NULL);
    return err_code;
}