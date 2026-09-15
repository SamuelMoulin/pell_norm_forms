import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    'font.size': 12,
    'font.family': 'serif'
})

def generer_heatmap_exclusion():
    etats = ['Asymmetry', 'Free', 'Obstruction', 'Dead Orbit']
    colonnes = ['(-1, -1)', '(1, -1)', '(-1, 1)', '(1, 1)']
    
    # Données issues de l'extraction
    donnees = np.array([
        [0, 134041, 0, 7464],
        [0, 13927, 0, 99491],
        [0, 0, 155342, 67539],
        [267141, 119501, 112045, 92240]
    ])
    
    fig, ax = plt.subplots(figsize=(8, 6))
    
    # Création d'une matrice masquée pour colorer différemment les zéros
    masque_zeros = donnees == 0
    cax = ax.matshow(donnees, cmap='Blues', alpha=0.8)
    
    # Superposer les zéros en rouge foncé pour les mettre en évidence
    ax.matshow(masque_zeros, cmap='Reds', alpha=0.3)

    ax.set_xticks(np.arange(len(colonnes)))
    ax.set_yticks(np.arange(len(etats)))
    ax.set_xticklabels(colonnes)
    ax.set_yticklabels(etats)
    
    ax.set_xlabel('Symboles de Legendre $(3|p), (5|p)$')
    ax.xaxis.set_label_position('top')
    
    for i in range(len(etats)):
        for j in range(len(colonnes)):
            valeur = donnees[i, j]
            texte = f"{valeur:,}".replace(',', ' ')
            couleur = 'white' if valeur == 0 or valeur > 150000 else 'black'
            poids = 'bold' if valeur == 0 else 'normal'
            ax.text(j, i, texte, ha='center', va='center', color=couleur, fontweight=poids)

    plt.tight_layout()
    plt.savefig('matrice_exclusion_legendre.pdf', format='pdf', dpi=300)
    print("Figure matrice_exclusion_legendre.pdf générée.")

if __name__ == '__main__':
    generer_heatmap_exclusion()