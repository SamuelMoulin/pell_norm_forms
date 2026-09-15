import sys
import pandas as pd

def main():
    try:
        df = pd.read_csv("cartographie_pell.csv")
        propres = df[df['etat'].isin(['OBSTRUCTION', 'LIBRE'])]
        counts = propres['etat'].value_counts()
        
        o = int(counts.get('OBSTRUCTION', 0))
        l = int(counts.get('LIBRE', 0))
        total = o + l
        
        print("OBSTRUCTION:", o)
        print("LIBRE:", l)
        print("TOTAL PROPRES:", total)
        
        if total > 0:
            ratio = (o * 100) // total
            reste = (o * 100) % total
            print(f"RATIO OBSTR: {ratio}% RESTE: {reste}")
    except Exception as e:
        print("ERREUR:", e)
        sys.exit(1)

if __name__ == "__main__":
    main()