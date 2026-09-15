import sys

def isprime(n):
    if n <= 1:
        return False
    if n <= 3:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True

def legendre(a, p):
    if p == 2:
        return 1
    return pow(a % p, (p - 1) // 2, p)

def rho_l_for_d2(l):
    if l == 2:
        return 1
    if legendre(2, l) != 1:
        return 0
    leg3 = legendre(3, l)
    leg5 = legendre(5, l)
    if leg3 == 1 or leg5 == 1:
        exceptions = {7, 31, 71, 79, 103, 127, 151, 167, 191, 199, 223, 239, 263, 271, 311, 359, 367, 383, 431, 439, 463, 479, 487}
        if l in exceptions:
            return 0
        return 1
    return 0

def restricted_products(limit=200):
    S2 = 1.0
    T2 = 1.0
    for l in range(7, limit + 1):
        if not isprime(l):
            continue
        if rho_l_for_d2(l):
            lam = 1 - l / (l**3 - 1)
            nu = 1 - l / ((l - 1) * (l**2 + 1))
            S2 *= lam
            T2 *= nu
    return S2, T2

def main():
    try:
        S2, T2 = restricted_products(200)
        print("S2 =", S2)
        print("T2 =", T2)
    except Exception as e:
        print("ERREUR:", e)
        sys.exit(1)

if __name__ == "__main__":
    main()