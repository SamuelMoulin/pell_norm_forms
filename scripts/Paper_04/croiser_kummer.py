import pandas as pd
import sys

def croiser_donnees(fichier_etats, fichier_immersion):
    try:
        df_etats = pd.read_csv(fichier_etats)
        df_immersion = pd.read_csv(fichier_immersion)
    except Exception as err:
        print("ERREUR", err)
        sys.exit(1)

    df_fusion = pd.merge(df_immersion, df_etats, on='module', how='inner')
    total_1_1 = len(df_fusion)
    
    print("TOTAL MODULES CLASSE (1,1) :", total_1_1)
    croisement = pd.crosstab(df_fusion['indice_immersion'], df_fusion['etat'])
    print(croisement)

    if 1 in croisement.index:
        total_indice_1 = int(croisement.loc[1].sum())
        print("\nANALYSE INDICE IMMERSION I=1 :", total_indice_1, "modules")
        for etat in croisement.columns:
            compte = int(croisement.loc[1, etat])
            ratio_entier = (compte * 100) // total_indice_1
            reste = (compte * 100) % total_indice_1
            print(etat, ":", compte, " Ratio:", ratio_entier, "reste", reste)

    if 'ORBITE_MORTE' in croisement.columns:
        morts_hors_indice_1 = df_fusion[(df_fusion['etat'] == 'ORBITE_MORTE') & (df_fusion['indice_immersion'] > 1)]
        total_morts = len(df_fusion[df_fusion['etat'] == 'ORBITE_MORTE'])
        if total_morts > 0:
            ratio_morts_hors = (len(morts_hors_indice_1) * 100) // total_morts
            reste_morts = (len(morts_hors_indice_1) * 100) % total_morts
            print("\nORBITES MORTES HORS I=1 :", len(morts_hors_indice_1), "sur", total_morts)
            print("RATIO :", ratio_morts_hors, "reste", reste_morts)

if __name__ == "__main__":
    croiser_donnees("cartographie_pell_opt.csv", "grille_immersion.csv")
