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
            return -1;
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
            return -1;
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

void analyser_grille_mathematique(int64_t limite_module) {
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

    printf("module,etat,periode,k_plus,k_moins\n");

    for (int64_t p = 3; p < limite_module; p++) {
        if (crible_modules[p] == 0) {
            int64_t reste_huit = p % 8;
            if (reste_huit == 1 || reste_huit == 7) {

                int64_t racine_cible = extraire_racine_modulaire(2, p);
                if (racine_cible == -1) {
                    continue;
                }

                int64_t racine_opposee = (p - racine_cible) % p;
                int64_t etat_precedent = 0;
                int64_t etat_courant = 1;
                int64_t indice_k = 1;
                int64_t indice_apparition_positive = -1;
                int64_t indice_apparition_negative = -1;
                int64_t periode = 0;

                while (1) {
                    if (etat_courant == racine_cible && indice_apparition_positive == -1) {
                        indice_apparition_positive = indice_k;
                    }
                    if (etat_courant == racine_opposee && indice_apparition_negative == -1) {
                        indice_apparition_negative = indice_k;
                    }

                    int64_t etat_suivant = (int64_t)(((__int128)2 * etat_courant + etat_precedent) % p);
                    etat_precedent = etat_courant;
                    etat_courant = etat_suivant;
                    indice_k++;

                    if (etat_precedent == 0 && etat_courant == 1) {
                        periode = indice_k - 1;
                        break;
                    }
                    if (indice_k > 2 * p + 2) {
                        fprintf(stderr, "ERREUR\n");
                        exit(EXIT_FAILURE);
                    }
                }

                if (indice_apparition_positive == -1 && indice_apparition_negative == -1) {
                    printf("%" PRId64 ",ORBITE_MORTE,%" PRId64 ",-1,-1\n", p, periode);
                } else if (indice_apparition_positive == -1 || indice_apparition_negative == -1) {
                    printf("%" PRId64 ",ASYMETRIE,%" PRId64 ",%" PRId64 ",%" PRId64 "\n", p, periode, indice_apparition_positive, indice_apparition_negative);
                } else {
                    if ((indice_apparition_positive % 2) == 0 && (indice_apparition_negative % 2) == 0) {
                        printf("%" PRId64 ",OBSTRUCTION,%" PRId64 ",%" PRId64 ",%" PRId64 "\n", p, periode, indice_apparition_positive, indice_apparition_negative);
                    } else {
                        printf("%" PRId64 ",LIBRE,%" PRId64 ",%" PRId64 ",%" PRId64 "\n", p, periode, indice_apparition_positive, indice_apparition_negative);
                    }
                }
            }
        }
    }
    free(crible_modules);
}

int main(void) {
    analyser_grille_mathematique(1000000);
    return 0;
}
