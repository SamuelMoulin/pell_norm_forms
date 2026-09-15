import pandas as pd

def test_purity(modulus, csv_file="cartographie_pell.csv"):
    df = pd.read_csv(csv_file)
    propres = df[df['etat'].isin(['OBSTRUCTION', 'LIBRE'])].copy()
    propres['mod'] = propres['module'] % modulus
    # Classes ayant au moins 10 éléments (pour éviter le bruit)
    counts = propres.groupby('mod').size()
    valid_residues = counts[counts >= 10].index
    pure = True
    for r in valid_residues:
        etats = propres[propres['mod'] == r]['etat'].unique()
        if len(etats) > 1:
            print(f"Module {modulus} : résidu {r} mélangé -> {etats}")
            pure = False
    if pure:
        print(f"Module {modulus} : TOUTES les classes bien peuplées sont PURES.")
        # Afficher la règle
        rule = {}
        for r in valid_residues:
            etat = propres[propres['mod'] == r]['etat'].iloc[0]
            rule[r] = etat
        print("Règle (résidu -> état) :")
        for r in sorted(rule.keys()):
            print(f"  {r:5d} -> {rule[r]}")
    else:
        print(f"Module {modulus} : classes mixtes détectées.")

# Exemple : tester modulo 8192
test_purity(8192)