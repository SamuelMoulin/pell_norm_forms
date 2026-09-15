import sys

def period_pell_mod(p):
    a, b = 0, 1
    k = 0
    while True:
        a, b = b, (2 * b + a) % p
        k += 1
        if a == 0 and b == 1:
            return k

def period_D_mod(p):
    period_P = period_pell_mod(p)
    N = 3 * period_P + 20
    P = [0, 1]
    for _ in range(2, N + 1):
        P.append((2 * P[-1] + P[-2]) % p)
    D = [(x * x - 2) % p for x in P]
    for r in range(1, period_P + 1):
        if period_P % r != 0:
            continue
        ok = True
        for i in range(period_P, len(D) - r):
            if D[i] != D[i + r]:
                ok = False
                break
        if ok:
            return r
    return 0

def legendre(a, p):
    if p == 2:
        return 1 if a % 2 == 1 else 0
    return pow(a % p, (p - 1) // 2, p)

def scan_primes(limit=200):
    primes = [p for p in range(2, limit + 1) if all(p % d != 0 for d in range(2, int(p**0.5) + 1))]
    print("p\tperiod_D\tperiod_P\t(2/p)\t(3/p)\t(5/p)\tp mod 8\tp mod 12")
    for p in primes:
        if p == 2:
            continue
        pd = period_D_mod(p)
        if pd == 3:
            pp = period_pell_mod(p)
            leg2 = legendre(2, p)
            leg3 = legendre(3, p)
            leg5 = legendre(5, p)
            mod8 = p % 8
            mod12 = p % 12
            print(f"{p}\t{pd}\t\t{pp}\t\t{leg2}\t{leg3}\t{leg5}\t{mod8}\t{mod12}")

def main():
    try:
        scan_primes(5000)
    except Exception as e:
        print("ERREUR:", e)
        sys.exit(1)

if __name__ == "__main__":
    main()