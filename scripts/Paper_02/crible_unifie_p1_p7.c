/*
 * crible_unifie_p1_p7.c — Reconstructed C/OpenMP source (v2.0.1)
 *
 * Reconstructed to match the CLI (`./crible_unifie_p1_p7 <limit>`), Sylow
 * projection logic, and `P_` output lines recorded in
 * `proof_and_logs/Paper_02/colab_stdout_densities.log`.
 * Intended to reproduce the `P_` result lines of that 10^11 log (not re-run at
 * full 10^11 scale; archived log also begins with a `Commands:`/`Results:` header).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <errno.h>
#include <omp.h>

void trap_error(const char* message) {
    fprintf(stderr, "%s\n", message);
    exit(EXIT_FAILURE);
}

uint64_t mult_mod(uint64_t a, uint64_t b, uint64_t p) {
    return (uint64_t)(((__uint128_t)a * b) % p);
}

uint64_t pow_mod(uint64_t base, uint64_t exp, uint64_t p) {
    uint64_t res = 1;
    base %= p;
    while (exp > 0) {
        if (exp & 1) res = mult_mod(res, base, p);
        base = mult_mod(base, base, p);
        exp >>= 1;
    }
    return res;
}

int32_t legendre(uint64_t a, uint64_t p) {
    uint64_t res = pow_mod(a, (p - 1) / 2, p);
    if (res == p - 1) return -1;
    if (res == 1) return 1;
    return 0;
}

uint64_t tonelli_shanks(uint64_t n, uint64_t p) {
    if (legendre(n, p) != 1) return 0;
    uint64_t q = p - 1;
    uint64_t s = 0;
    while (q % 2 == 0) {
        q /= 2;
        s++;
    }
    if (s == 1) return pow_mod(n, (p + 1) / 4, p);
    uint64_t z = 2;
    while (legendre(z, p) != -1) z++;
    uint64_t m = s;
    uint64_t c = pow_mod(z, q, p);
    uint64_t t = pow_mod(n, q, p);
    uint64_t r = pow_mod(n, (q + 1) / 2, p);
    while (t != 0 && t != 1) {
        uint64_t t2i = t;
        uint64_t i = 0;
        for (i = 1; i < m; i++) {
            t2i = mult_mod(t2i, t2i, p);
            if (t2i == 1) break;
        }
        uint64_t b = c;
        for (uint64_t j = 0; j < m - i - 1; j++) b = mult_mod(b, b, p);
        m = i;
        c = mult_mod(b, b, p);
        t = mult_mod(t, c, p);
        r = mult_mod(r, b, p);
    }
    return r;
}

void print_division(const char* label, uint64_t num, uint64_t den) {
    if (den == 0) {
        printf("%s: ERR_DIV_0\n", label);
        return;
    }
    uint64_t q = num / den;
    uint64_t r = num % den;
    printf("%s: %" PRIu64 " / %" PRIu64 " | Q: %" PRIu64 " R: %" PRIu64 "\n", label, num, den, q, r);
}

int main(int argc, char** argv) {
    if (argc != 2) trap_error("ERR_ARGS");
    errno = 0;
    char* endptr;
    uint64_t limit = strtoull(argv[1], &endptr, 10);
    if (errno != 0 || *endptr != '\0' || limit < 2) trap_error("ERR_LIMIT");

    uint8_t* sieve = calloc((limit / 8) + 1, sizeof(uint8_t));
    if (!sieve) trap_error("ERR_ALLOC_SIEVE");

    for (uint64_t i = 2; i * i <= limit; i++) {
        if (!(sieve[i / 8] & (1 << (i % 8)))) {
            for (uint64_t j = i * i; j <= limit; j += i) sieve[j / 8] |= (1 << (j % 8));
        }
    }

    uint64_t limit_sqrt = 0;
    while (limit_sqrt * limit_sqrt <= limit) limit_sqrt++;

    uint64_t* small_primes = malloc(limit_sqrt * sizeof(uint64_t));
    if (!small_primes) trap_error("ERR_ALLOC_PRIMES");

    uint64_t nb_small = 0;
    for (uint64_t i = 3; i <= limit_sqrt; i += 2) {
        if (!(sieve[i / 8] & (1 << (i % 8)))) small_primes[nb_small++] = i;
    }

    uint64_t c_tot_p1 = 0, c_t3_p1 = 0, c_t5_p1 = 0, c_Mv_p1 = 0, c_Mw_p1 = 0;
    uint64_t c_tot_p7 = 0, c_t3_p7 = 0, c_t5_p7 = 0, c_Mv_p7 = 0, c_Mw_p7 = 0;

    #pragma omp parallel for schedule(dynamic, 1000) reduction(+:c_tot_p1,c_t3_p1,c_t5_p1,c_Mv_p1,c_Mw_p1, c_tot_p7,c_t3_p7,c_t5_p7,c_Mv_p7,c_Mw_p7)
    for (uint64_t p = 17; p <= limit; p++) {
        if (sieve[p / 8] & (1 << (p % 8))) continue;
        uint64_t r8 = p % 8;
        if (r8 != 1 && r8 != 7) continue;

        uint64_t e = 0;
        uint64_t d = p - 1;
        while (d % 2 == 0) {
            d /= 2;
            e++;
        }

        uint64_t epsilon = (1 + tonelli_shanks(2, p)) % p;
        int32_t has_t3 = (legendre(3, p) == 1) ? 1 : 0;
        int32_t has_t5 = (legendre(5, p) == 1) ? 1 : 0;

        uint64_t t3 = 0, t5 = 0, mv = 0, mw = 0;

        if (has_t3 || has_t5) {
            uint64_t factors[64];
            uint64_t nb_fact = 0;
            uint64_t temp = d;
            for (uint64_t i = 0; i < nb_small && small_primes[i] * small_primes[i] <= temp; i++) {
                uint64_t q = small_primes[i];
                if (temp % q == 0) {
                    factors[nb_fact++] = q;
                    while (temp % q == 0) temp /= q;
                }
            }
            if (temp > 1) factors[nb_fact++] = temp;

            uint64_t ord = p - 1;
            uint64_t e2 = e;
            while (e2 > 0 && pow_mod(epsilon, ord / 2, p) == 1) {
                ord /= 2;
                e2--;
            }
            for (uint64_t i = 0; i < nb_fact; i++) {
                uint64_t ell = factors[i];
                while (ord % ell == 0 && pow_mod(epsilon, ord / ell, p) == 1) ord /= ell;
            }

            uint64_t odd_ord = ord;
            while (odd_ord % 2 == 0) odd_ord /= 2;

            if (has_t3) {
                t3 = 1;
                uint64_t proj = (2 + tonelli_shanks(3, p)) % p;
                for (uint64_t i = 0; i < e; i++) proj = mult_mod(proj, proj, p);
                if (pow_mod(proj, odd_ord, p) == 1) mv = 1;
            }
            if (has_t5) {
                t5 = 1;
                uint64_t proj = (2 + tonelli_shanks(5, p)) % p;
                for (uint64_t i = 0; i < e; i++) proj = mult_mod(proj, proj, p);
                if (pow_mod(proj, odd_ord, p) == 1) mw = 1;
            }
        }

        if (r8 == 1) {
            c_tot_p1++; c_t3_p1 += t3; c_t5_p1 += t5; c_Mv_p1 += mv; c_Mw_p1 += mw;
        } else {
            c_tot_p7++; c_t3_p7 += t3; c_t5_p7 += t5; c_Mv_p7 += mv; c_Mw_p7 += mw;
        }
    }

    free(sieve);
    free(small_primes);

    printf("P_1_MOD_8_TOT: %" PRIu64 "\n", c_tot_p1);
    printf("P_1_MOD_8_T3: %" PRIu64 "\n", c_t3_p1);
    printf("P_1_MOD_8_T5: %" PRIu64 "\n", c_t5_p1);
    print_division("P_1_CHEBOTAREV_T3", c_t3_p1, c_tot_p1);
    print_division("P_1_CHEBOTAREV_T5", c_t5_p1, c_tot_p1);
    print_division("P_1_DENSITE_MV", c_Mv_p1, c_t3_p1);
    print_division("P_1_DENSITE_MW", c_Mw_p1, c_t5_p1);

    printf("P_7_MOD_8_TOT: %" PRIu64 "\n", c_tot_p7);
    printf("P_7_MOD_8_T3: %" PRIu64 "\n", c_t3_p7);
    printf("P_7_MOD_8_T5: %" PRIu64 "\n", c_t5_p7);
    print_division("P_7_CHEBOTAREV_T3", c_t3_p7, c_tot_p7);
    print_division("P_7_CHEBOTAREV_T5", c_t5_p7, c_tot_p7);
    print_division("P_7_DENSITE_MV", c_Mv_p7, c_t3_p7);
    print_division("P_7_DENSITE_MW", c_Mw_p7, c_t5_p7);

    return 0;
}
