import sys
import pandas as pd

def symbole_legendre(a, p):
    try:
        res = pow(int(a), int(p - 1) // 2, int(p))
        if res == p - 1:
            return -1
        if res == 1:
            return 1
        return 0
    except Exception as err:
        print("ERREUR", err)
        sys.exit(1)

def evaluer_grille_mathematique(chemin_fichier):
    try:
        df = pd.read_csv(chemin_fichier)
        df['sym_3'] = df['module'].apply(lambda x: symbole_legendre(3, x))
        df['sym_5'] = df['module'].apply(lambda x: symbole_legendre(5, x))
        
        matrice_etats = pd.crosstab(df['etat'], [df['sym_3'], df['sym_5']])
        print(matrice_etats)
    except Exception as err:
        print("ERREUR", err)
        sys.exit(1)

if __name__ == "__main__":
    evaluer_grille_mathematique("cartographie_pell_opt.csv")