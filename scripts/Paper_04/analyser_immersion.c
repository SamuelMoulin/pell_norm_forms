#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>

int64_t puissance_modulaire(int64_t base, int64_t exposant, int64_t modulo) {
    int64_t resultat = 1;
    base = (base % modulo + modulo) % modulo;
    while (exposant > 0) {
        if (exposant % 2 == 1) {
            resultat = (int64_t)(((__int128)resultat * base) % modulo);
        }
        base = (int64_t)(((__int128)base * base) % modulo);
        exposant = exposant / 2;
    }
    return resultat;
}

int64_t extraire_racine_modulaire(int64_t valeur, int64_t modulo) {
    if (modulo == 2) {
        return valeur % 2;
    }
    if (puissance_modulaire(valeur, (modulo - 1) / 2, modulo) != 1) {
        return -1;
    }
    int64_t q = modulo - 1;
    int64_t s = 0;
    while (q % 2 == 0) {
        s += 1;
        q /= 2;
    }
    if (s == 1) {
        return puissance_modulaire(valeur, (modulo + 1) / 4, modulo);
    }
    int64_t z = 2;
    while (puissance_modulaire(z, (modulo - 1) / 2, modulo) != modulo - 1) {
        z += 1;
        if (z >= modulo) {
            fprintf(stderr, "ERREUR\n");
            exit(EXIT_FAILURE);
        }
    }
    int64_t c = puissance_modulaire(z, q, modulo);
    int64_t r = puissance_modulaire(valeur, (q + 1) / 2, modulo);
    int64_t t = puissance_modulaire(valeur, q, modulo);
    int64_t m = s;
    while (t != 1) {
        int64_t t2 = t;
        int64_t i = 0;
        for (i = 1; i < m; i++) {
            t2 = (int64_t)(((__int128)t2 * t2) % modulo);
            if (t2 == 1) {
                break;
            }
        }
        if (i == m) {
            fprintf(stderr, "ERREUR\n");
            exit(EXIT_FAILURE);
        }
        int64_t b = c;
        for (int64_t j = 0; j < m - i - 1; j++) {
            b = (int64_t)(((__int128)b * b) % modulo);
        }
        r = (int64_t)(((__int128)r * b) % modulo);
        c = (int64_t)(((__int128)b * b) % modulo);
        t = (int64_t)(((__int128)t * c) % modulo);
        m = i;
    }
    return r;
}

int64_t determiner_ordre(int64_t element, int64_t p) {
    int64_t ordre = p - 1;
    int64_t n = p - 1;
    for (int64_t i = 2; i * i <= n; i++) {
        if (n % i == 0) {
            while (ordre % i == 0 && puissance_modulaire(element, ordre / i, p) == 1) {
                ordre /= i;
            }
            while (n % i == 0) {
                n /= i;
            }
        }
    }
    if (n > 1 && ordre % n == 0 && puissance_modulaire(element, ordre / n, p) == 1) {
        ordre /= n;
    }
    return ordre;
}

void analyser_grille_immersion(int64_t limite_module) {
    if (limite_module <= 0 || (uint64_t)limite_module > SIZE_MAX / sizeof(uint8_t)) {
        fprintf(stderr, "ERREUR\n");
        exit(EXIT_FAILURE);
    }
    uint8_t *crible_modules = calloc(limite_module, sizeof(uint8_t));
    if (!crible_modules) {
        fprintf(stderr, "ERREUR\n");
        exit(EXIT_FAILURE);
    }
    for (uint64_t i = 2; i <= (uint64_t)limite_module / i; i++) {
        if (crible_modules[i] == 0) {
            for (uint64_t j = i * i; j < (uint64_t)limite_module; j += i) {
                crible_modules[j] = 1;
            }
        }
    }
    FILE *out = fopen("grille_immersion.csv", "w");
    if (!out) {
        fprintf(stderr, "ERREUR\n");
        exit(EXIT_FAILURE);
    }
    fprintf(out, "module,indice_immersion\n");
    for (int64_t p = 3; p < limite_module; p++) {
        if (crible_modules[p] == 0) {
            if (p % 8 == 1 || p % 8 == 7) {
                int64_t sym_3 = puissance_modulaire(3, (p - 1) / 2, p);
                int64_t sym_5 = puissance_modulaire(5, (p - 1) / 2, p);
                if (sym_3 == 1 && sym_5 == 1) {
                    int64_t racine_2 = extraire_racine_modulaire(2, p);
                    if (racine_2 != -1) {
                        int64_t epsilon = (1 + racine_2) % p;
                        int64_t ordre = determiner_ordre(epsilon, p);
                        int64_t indice = (p - 1) / ordre;
                        fprintf(out, "%" PRId64 ",%" PRId64 "\n", p, indice);
                    }
                }
            }
        }
    }
    fclose(out);
    free(crible_modules);
}

int main(void) {
    analyser_grille_immersion(100000000);
    return 0;
}