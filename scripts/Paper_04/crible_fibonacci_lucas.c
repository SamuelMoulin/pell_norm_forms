#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <inttypes.h>
#include <errno.h>
#include <gmp.h>

int main(int argc, char** argv) {
    if (argc != 2) {
        fprintf(stderr, "ERR_ARGS\n");
        return EXIT_FAILURE;
    }

    errno = 0;
    char* endptr;
    int64_t n_max = strtoll(argv[1], &endptr, 10);

    if (errno != 0 || *endptr != '\0' || n_max < 3) {
        fprintf(stderr, "ERR_NMAX\n");
        return EXIT_FAILURE;
    }

    if (n_max > INT64_MAX - 1) {
        fprintf(stderr, "ERR_OVERFLOW_RISK\n");
        return EXIT_FAILURE;
    }

    mpz_t f_prev, f_curr, f_next;
    mpz_t l_prev, l_curr, l_next;
    mpz_t dn, en, temp;

    mpz_inits(f_prev, f_curr, f_next, l_prev, l_curr, l_next, dn, en, temp, NULL);

    mpz_set_ui(f_prev, 1);
    mpz_set_ui(f_curr, 1);
    mpz_set_ui(l_prev, 1);
    mpz_set_ui(l_curr, 3);

    int64_t n = 3;

    while (n <= n_max) {
        mpz_add(f_next, f_curr, f_prev);
        mpz_add(l_next, l_curr, l_prev);

        mpz_mul(temp, f_next, f_next);
        mpz_sub_ui(dn, temp, 2);

        mpz_mul(temp, l_next, l_next);
        mpz_sub_ui(en, temp, 2);

        int p_dn = mpz_probab_prime_p(dn, 50);
        int p_en = mpz_probab_prime_p(en, 50);

        if ((n & 1) && p_dn > 0 && p_en > 0) {
            printf("FIBONACCI_LUCAS_COUPLED_PAIR_FOUND_AT_N_%" PRId64 "\n", n);
            gmp_printf("DN: %Zd\n", dn);
            gmp_printf("EN: %Zd\n", en);
            printf("----------------------------------------\n");
        }

        mpz_set(f_prev, f_curr);
        mpz_set(f_curr, f_next);
        mpz_set(l_prev, l_curr);
        mpz_set(l_curr, l_next);
        n++;
    }

    mpz_clears(f_prev, f_curr, f_next, l_prev, l_curr, l_next, dn, en, temp, NULL);
    return EXIT_SUCCESS;
}