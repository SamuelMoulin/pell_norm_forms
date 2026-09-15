#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <errno.h>
#include <omp.h>

void erreur_critique(const char* message) {
    fprintf(stderr, "[!] Erreur critique : %s\n", message);
    exit(EXIT_FAILURE);
}

uint64_t mult_mod(uint64_t a, uint64_t b, uint64_t p) {
    return (uint64_t)(((__uint128_t)a * b) % p);
}

uint64_t pow_mod(uint64_t base, uint64_t exp, uint64_t p) {
    uint64_t res = 1;
    base %= p;
    while (exp > 0) {
        if (exp % 2 == 1) res = mult_mod(res, base, p);
        base = mult_mod(base, base, p);
        exp /= 2;
    }
    return res;
}

int legendre(uint64_t a, uint64_t p) {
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
    while (legendre(z, p) != -1) {
        z++;
    }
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
        for (uint64_t j = 0; j < m - i - 1; j++) {
            b = mult_mod(b, b, p);
        }
        m = i;
        c = mult_mod(b, b, p);
        t = mult_mod(t, c, p);
        r = mult_mod(r, b, p);
    }
    return r;
}

int main(int argc, char** argv) {
    if (argc != 2) {
        erreur_critique("Usage: ./crible_densites_10e9 <limite>");
    }

    errno = 0;
    char* endptr;
    uint64_t limite = strtoull(argv[1], &endptr, 10);
    if (errno != 0 || *endptr != '\0' || limite < 2) {
        erreur_critique("Limite invalide.");
    }

    uint8_t* crible = calloc((limite / 8) + 1, sizeof(uint8_t));
    if (!crible) erreur_critique("Echec allocation memoire crible.");

    for (uint64_t i = 2; i * i <= limite; i++) {
        if (!(crible[i / 8] & (1 << (i % 8)))) {
            for (uint64_t j = i * i; j <= limite; j += i) {
                crible[j / 8] |= (1 << (j % 8));
            }
        }
    }

    uint64_t limite_racine = 0;
    while (limite_racine * limite_racine <= limite) limite_racine++;
    
    uint64_t* petits_premiers = malloc(limite_racine * sizeof(uint64_t));
    if (!petits_premiers) erreur_critique("Echec allocation petits premiers.");
    int nb_petits = 0;
    for (uint64_t i = 3; i <= limite_racine; i += 2) {
        if (!(crible[i / 8] & (1 << (i % 8)))) {
            petits_premiers[nb_petits++] = i;
        }
    }

    uint64_t compte_total_p1 = 0;
    uint64_t compte_target_3 = 0;
    uint64_t compte_target_5 = 0;
    uint64_t compte_Mv_vrai = 0;
    uint64_t compte_Mw_vrai = 0;

    printf("[*] Demarrage du crible sur %" PRIu64 " premiers...\n", limite);

    #pragma omp parallel for schedule(dynamic, 1000) reduction(+:compte_total_p1, compte_target_3, compte_target_5, compte_Mv_vrai, compte_Mw_vrai)
    for (uint64_t p = 17; p <= limite; p++) {
        if (!(crible[p / 8] & (1 << (p % 8)))) {
            if (p % 8 == 1) {
                compte_total_p1++;
                
                uint64_t e = 0;
                uint64_t d = p - 1;
                while (d % 2 == 0) {
                    d /= 2;
                    e++;
                }

                uint64_t racine_2 = tonelli_shanks(2, p);
                uint64_t epsilon = (1 + racine_2) % p;
                
                int has_target_3 = (legendre(3, p) == 1);
                int has_target_5 = (legendre(5, p) == 1);

                if (has_target_3 || has_target_5) {
                    uint64_t facteurs[64];
                    int nb_fact = 0;
                    uint64_t temp = d;
                    for (int i = 0; i < nb_petits && (uint64_t)petits_premiers[i] * petits_premiers[i] <= temp; i++) {
                        uint64_t q = petits_premiers[i];
                        if (temp % q == 0) {
                            facteurs[nb_fact++] = q;
                            while (temp % q == 0) temp /= q;
                        }
                    }
                    if (temp > 1) facteurs[nb_fact++] = temp;

                    uint64_t ord = p - 1;
                    uint64_t e2 = e;
                    while (e2 > 0 && pow_mod(epsilon, ord / 2, p) == 1) {
                        ord /= 2;
                        e2--;
                    }
                    for (int i = 0; i < nb_fact; i++) {
                        uint64_t ell = facteurs[i];
                        while (ord % ell == 0 && pow_mod(epsilon, ord / ell, p) == 1) {
                            ord /= ell;
                        }
                    }

                    uint64_t odd_ord = ord;
                    while (odd_ord % 2 == 0) odd_ord /= 2;

                    if (has_target_3) {
                        compte_target_3++;
                        uint64_t racine_3 = tonelli_shanks(3, p);
                        uint64_t target_v = (2 + racine_3) % p;
                        
                        uint64_t proj_v = target_v;
                        for (uint64_t i = 0; i < e; i++) {
                            proj_v = mult_mod(proj_v, proj_v, p);
                        }
                        
                        int M_v = (pow_mod(proj_v, odd_ord, p) == 1);
                        if (M_v) compte_Mv_vrai++;
                    }

                    if (has_target_5) {
                        compte_target_5++;
                        uint64_t racine_5 = tonelli_shanks(5, p);
                        uint64_t target_w = (2 + racine_5) % p;
                        
                        uint64_t proj_w = target_w;
                        for (uint64_t i = 0; i < e; i++) {
                            proj_w = mult_mod(proj_w, proj_w, p);
                        }
                        
                        int M_w = (pow_mod(proj_w, odd_ord, p) == 1);
                        if (M_w) compte_Mw_vrai++;
                    }
                }
            }
        }
    }

    free(crible);
    free(petits_premiers);
    
    printf("[+] Crible termine.\n");
    printf("- Premiers p = 1 mod 8 : %" PRIu64 "\n", compte_total_p1);
    printf("- Cibles (3/p)=1       : %" PRIu64 "\n", compte_target_3);
    printf("- Cibles (5/p)=1       : %" PRIu64 "\n", compte_target_5);
    printf("- Total M_v valides    : %" PRIu64 "\n", compte_Mv_vrai);
    printf("- Total M_w valides    : %" PRIu64 "\n", compte_Mw_vrai);

    if (compte_target_3 > 0) {
        uint64_t div_Mv = (compte_Mv_vrai * 100) / compte_target_3;
        uint64_t reste_Mv = (compte_Mv_vrai * 100) % compte_target_3;
        printf("- Densite locale M_v   : %" PRIu64 "%% (reste %" PRIu64 ")\n", div_Mv, reste_Mv);
    }
    
    if (compte_target_5 > 0) {
        uint64_t div_Mw = (compte_Mw_vrai * 100) / compte_target_5;
        uint64_t reste_Mw = (compte_Mw_vrai * 100) % compte_target_5;
        printf("- Densite locale M_w   : %" PRIu64 "%% (reste %" PRIu64 ")\n", div_Mw, reste_Mw);
    }

    return 0;
}