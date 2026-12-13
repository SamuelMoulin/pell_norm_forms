#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Validation expérimentale de la théorie de Kummer-Chebotarev pour les formes normes de Pell.
Auteurs : Samuel Moulin
Date : Juillet 2026

NOTE DE RECONSTRUCTION (v2.0.1) :
Reconstruction ré-indentée à partir du fichier `Pell_validation.py` archivé sans
indentation dans le dépôt initial. Différences exactes hors ré-indentation et
recollage de deux commentaires coupés :
  1. `TN = len(set(primes) - (A | B))` (`primes` étant une liste et `A | B` un ensemble) ;
  2. ajout de `import argparse` et des options CLI non intrusives (`--d-max`,
     `--max-k`, `--max-p`) conservant les valeurs par défaut d'origine
     (`D_MIN = 2`, `D_MAX = 50000`, `MAX_K = 300`, `MAX_P = 100`) ;
  3. conservation à l'identique des lignes d'import SymPy d'origine (y compris
     le double import historique de `sqrt_mod` ; `kronecker_symbol` requiert
     `sympy>=1.13`).

Ce script reproduit les trois tests décrits dans l'article :
- Test 1 : prédicteur basé sur les diviseurs de d^2±1
- Test 2 : prédicteur basé sur le symbole de Kronecker (condition nécessaire)
- Test 3 : prédicteur avec activation de Kummer (corps voisins)
Les métriques calculées sont : précision, rappel, F1, et les matrices de confusion.
"""
import argparse
import math
import time
from collections import defaultdict, Counter
from multiprocessing import Pool, cpu_count
from sympy import factorint, isprime, kronecker_symbol, sqrt_mod
from sympy.ntheory.residue_ntheory import sqrt_mod


# -----------------------------------------------------------
# 1. Fonctions arithmétiques de base
# -----------------------------------------------------------
def is_fundamental_discriminant(d):
    """
    Vérifie si d est un discriminant fondamental.
    Un discriminant fondamental est soit :
    - d ≡ 1 mod 4 et sans facteur carré
    - d = 4m avec m ≡ 2 ou 3 mod 4, et m sans facteur carré
    """
    if d <= 1:
        return False
    if d % 4 == 1:
        # d ≡ 1 mod 4 : doit être squarefree
        return all(e == 1 for e in factorint(d).values())
    elif d % 4 == 0:
        m = d // 4
        if m % 4 in (2, 3) and all(e == 1 for e in factorint(m).values()):
            return True
        return False
    else:
        return False


def fundamental_discriminant(d):
    """
    Retourne le discriminant fondamental Δ_d du corps Q(√d).
    Si d est squarefree, Δ_d = d si d ≡ 1 mod 4, sinon 4d.
    """
    if d % 4 == 1:
        return d
    else:
        return 4 * d


def squarefree(n):
    """Partie sans facteur carré de n."""
    fac = factorint(n)
    sf = 1
    for p in fac:
        sf *= p
    return sf


def kronecker(a, n):
    """Symbole de Kronecker (a/n) pour n entier positif."""
    return kronecker_symbol(a, n)


# -----------------------------------------------------------
# 2. Suite de Pell et diviseurs réels
# -----------------------------------------------------------
def pell_sequence(d, max_k):
    """
    Génère la suite de Pell généralisée pour le discriminant d.
    Retourne les listes P_k et D_k = P_k^2 - d pour k=0..max_k.
    """
    P = [0, 1]
    for k in range(2, max_k + 1):
        P.append(2 * P[-1] + P[-2])
    D = [p * p - d for p in P]
    return P, D


def actual_divisors(d, max_k, primes):
    """
    Retourne l'ensemble des premiers p (parmi la liste primes) qui divisent
    au moins un D_k pour k=1..max_k.
    """
    P, D = pell_sequence(d, max_k)
    divisors = set()
    for k in range(1, max_k + 1):
        val = abs(D[k])
        if val == 0:
            # D_k = 0 => tous les p divisent, mais cela n'arrive jamais pour d>0
            continue
        # Factorisation partielle pour détecter les petits facteurs premiers
        tmp = val
        for p in primes:
            if tmp % p == 0:
                divisors.add(p)
                while tmp % p == 0:
                    tmp //= p
                if tmp == 1:
                    break
    return divisors


# -----------------------------------------------------------
# 3. Prédicteurs
# -----------------------------------------------------------
def predictor1(d, primes):
    """Prédicteur 1 : p divise d^2-1 ou d^2+1."""
    n1 = d * d - 1
    n2 = d * d + 1
    res = set()
    for p in primes:
        if n1 % p == 0 or n2 % p == 0:
            res.add(p)
    return res


def predictor2(d, primes):
    """
    Prédicteur 2 : condition nécessaire de Chebotarev.
    p doit être scindé ou ramifié dans Q(√d) :
    Kronecker(Δ_d, p) != -1.
    """
    Delta = fundamental_discriminant(d)
    res = set()
    for p in primes:
        if p == 2:
            # Traitement spécial : 2 est ramifié si d ≡ 2,3 mod 4, sinon inerte ou scindé
            # Pour simplifier, on inclut toujours 2 (car il peut diviser D_k)
            res.add(2)
            continue
        k = kronecker(Delta, p)
        if k != -1:  # 0 ou 1
            res.add(p)
    return res


def predictor3(d, primes):
    """
    Prédicteur 3 : condition nécessaire + activation de Kummer via les corps voisins.
    p doit vérifier :
    - Kronecker(Δ_d, p) != -1
    - Kronecker(Δ_{sf(d^2-1)}, p) != -1
    - Kronecker(Δ_{sf(d^2+1)}, p) != -1
    """
    Delta = fundamental_discriminant(d)
    sf_minus = squarefree(d * d - 1)
    sf_plus = squarefree(d * d + 1)
    Delta_minus = fundamental_discriminant(sf_minus)
    Delta_plus = fundamental_discriminant(sf_plus)
    res = set()
    for p in primes:
        if p == 2:
            res.add(2)
            continue
        if kronecker(Delta, p) == -1:
            continue
        if kronecker(Delta_minus, p) == -1:
            continue
        if kronecker(Delta_plus, p) == -1:
            continue
        res.add(p)
    return res


# -----------------------------------------------------------
# 4. Statistiques pour un d donné
# -----------------------------------------------------------
def compute_stats_for_d(d, max_k, primes):
    """
    Calcule pour un d donné :
    - B : ensemble des diviseurs réels
    - A1, A2, A3 : prédicteurs
    - Retourne les métriques (TP, FP, FN, TN) pour chaque prédicteur
    """
    primes_set = set(primes)
    B = actual_divisors(d, max_k, primes)
    A1 = predictor1(d, primes)
    A2 = predictor2(d, primes)
    A3 = predictor3(d, primes)
    stats = {}
    for name, A in [('A1', A1), ('A2', A2), ('A3', A3)]:
        TP = len(A & B)
        FP = len(A - B)
        FN = len(B - A)
        TN = len(primes_set - (A | B))
        stats[name] = {'TP': TP, 'FP': FP, 'FN': FN, 'TN': TN}
    return stats


# -----------------------------------------------------------
# 5. Agrégation et affichage
# -----------------------------------------------------------
def aggregate_stats(all_stats):
    """
    Agrège les statistiques sur tous les d.
    Retourne un dictionnaire avec les totaux pour chaque prédicteur.
    """
    totals = defaultdict(lambda: {'TP': 0, 'FP': 0, 'FN': 0, 'TN': 0})
    for stats in all_stats:
        for name in stats:
            for key in stats[name]:
                totals[name][key] += stats[name][key]
    return totals


def compute_metrics(totals):
    """
    Calcule précision, rappel, F1 à partir des totaux.
    """
    metrics = {}
    for name in totals:
        TP = totals[name]['TP']
        FP = totals[name]['FP']
        FN = totals[name]['FN']
        TN = totals[name]['TN']
        precision = TP / (TP + FP) if (TP + FP) > 0 else 0
        recall = TP / (TP + FN) if (TP + FN) > 0 else 0
        f1 = 2 * precision * recall / (precision + recall) if (precision + recall) > 0 else 0
        metrics[name] = {
            'TP': TP, 'FP': FP, 'FN': FN, 'TN': TN,
            'precision': precision, 'recall': recall, 'f1': f1
        }
    return metrics


# -----------------------------------------------------------
# 6. Exécution principale
# -----------------------------------------------------------
def main():
    parser = argparse.ArgumentParser(description="Validation Kummer-Chebotarev sur les formes normes de Pell.")
    parser.add_argument("--d-max", type=int, default=50000, help="Borne supérieure sur d (défaut : 50000)")
    parser.add_argument("--max-k", type=int, default=300, help="Nombre de termes de Pell testés (défaut : 300)")
    parser.add_argument("--max-p", type=int, default=100, help="Borne supérieure sur les premiers p (défaut : 100)")
    cli_args = parser.parse_args()

    # Paramètres
    D_MIN = 2
    D_MAX = cli_args.d_max
    MAX_K = cli_args.max_k
    MAX_P = cli_args.max_p
    NUM_WORKERS = cpu_count()

    # Liste des discriminants fondamentaux
    d_list = [d for d in range(D_MIN, D_MAX + 1) if is_fundamental_discriminant(d)]
    print(f"Nombre de discriminants fondamentaux dans [{D_MIN}, {D_MAX}] : {len(d_list)}")

    # Liste des premiers
    primes = [p for p in range(2, MAX_P + 1) if isprime(p)]
    print(f"Premiers utilisés : {primes}")

    # Préparation des arguments pour le parallélisme
    args = [(d, MAX_K, primes) for d in d_list]

    # Parallélisation
    print(f"Lancement sur {NUM_WORKERS} cœurs...")
    start_time = time.time()
    with Pool(NUM_WORKERS) as pool:
        all_stats = pool.starmap(compute_stats_for_d, args)
    elapsed = time.time() - start_time
    print(f"Calcul terminé en {elapsed:.2f} secondes.")

    # Agrégation
    totals = aggregate_stats(all_stats)
    metrics = compute_metrics(totals)

    # Affichage des résultats globaux
    print("\n=== RÉSULTATS GLOBAUX ===")
    print("\nPrédicteur 1 (diviseurs de d^2±1)")
    m = metrics['A1']
    print(f" TP: {m['TP']}, FP: {m['FP']}, FN: {m['FN']}, TN: {m['TN']}")
    print(f" Précision: {m['precision']:.4f}, Rappel: {m['recall']:.4f}, F1: {m['f1']:.4f}")
    print("\nPrédicteur 2 (Kronecker, condition nécessaire)")
    m = metrics['A2']
    print(f" TP: {m['TP']}, FP: {m['FP']}, FN: {m['FN']}, TN: {m['TN']}")
    print(f" Précision: {m['precision']:.4f}, Rappel: {m['recall']:.4f}, F1: {m['f1']:.4f}")
    print("\nPrédicteur 3 (Kronecker + activation de Kummer)")
    m = metrics['A3']
    print(f" TP: {m['TP']}, FP: {m['FP']}, FN: {m['FN']}, TN: {m['TN']}")
    print(f" Précision: {m['precision']:.4f}, Rappel: {m['recall']:.4f}, F1: {m['f1']:.4f}")


if __name__ == "__main__":
    main()
