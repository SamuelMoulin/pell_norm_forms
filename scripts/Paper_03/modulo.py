import pandas as pd
import sys

def analyse_modulo(df_propres, modulus):
    df_propres['mod'] = df_propres['module'] % modulus
    table = df_propres.groupby(['mod', 'etat']).size().unstack(fill_value=0)
    if 'LIBRE' not in table.columns:
        table['LIBRE'] = 0
    if 'OBSTRUCTION' not in table.columns:
        table['OBSTRUCTION'] = 0
    table['total'] = table['LIBRE'] + table['OBSTRUCTION']
    return table

def main():
    try:
        df = pd.read_csv("cartographie_pell.csv")
    except Exception:
        sys.exit(1)
        
    propres = df[df['etat'].isin(['OBSTRUCTION', 'LIBRE'])].copy()
    
    admissible_mod64 = [r for r in range(1, 64, 2) if r % 8 in (1, 7)]
    admissible_mod128 = [r for r in range(1, 128, 2) if r % 8 in (1, 7)]

    print("\n======= Modulo 64 =======")
    tab64 = analyse_modulo(propres, 64)
    for r in admissible_mod64:
        if r not in tab64.index:
            continue
        row = tab64.loc[r]
        libre = int(row['LIBRE'])
        obstr = int(row['OBSTRUCTION'])
        total = libre + obstr
        if total == 0:
            continue
        num = (obstr * 64) // total
        reste = (obstr * 64) % total
        print(f"{r:3d}  {libre:7d}  {obstr:7d}  {total:7d}  Ratio: {num:3d}/64 Reste: {reste}")

    print("\n======= Modulo 128 =======")
    tab128 = analyse_modulo(propres, 128)
    for r in admissible_mod128:
        if r not in tab128.index:
            continue
        row = tab128.loc[r]
        libre = int(row['LIBRE'])
        obstr = int(row['OBSTRUCTION'])
        total = libre + obstr
        if total < 10:
            continue
        ratio = (obstr * 100) // total
        reste = (obstr * 100) % total
        print(f"{r:3d}  {libre:7d}  {obstr:7d}  {total:7d}  Ratio: {ratio:3d}% Reste: {reste}")

if __name__ == "__main__":
    main()