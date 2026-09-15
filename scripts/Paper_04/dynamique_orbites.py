import sys

def period_pell_mod(p):
    if p == 2:
        return 1
    a, b = 0, 1
    k = 0
    while True:
        a, b = b, (2 * b + a) % p
        k += 1
        if a == 0 and b == 1:
            return k

def find_cycle_final(sequence):
    seen = {}
    for i, val in enumerate(sequence):
        if val in seen:
            start = seen[val]
            cycle = sequence[start:i]
            L = len(cycle)
            if L == 0:
                continue
            ok = True
            for j in range(min(L, len(sequence) - i)):
                if sequence[start + j] != sequence[start + j + L]:
                    ok = False
                    break
            if ok:
                return cycle
        seen[val] = i
    return []

def period_D_mod(d, p, max_k=None):
    if max_k is None:
        max_k = period_pell_mod(p) * 4 + 20
    P = [0, 1]
    for _ in range(2, max_k + 1):
        P.append((2 * P[-1] + P[-2]) % p)
    D = [(x * x - d) % p for x in P]
    cycle = find_cycle_final(D)
    return len(cycle)

def legendre_symbol(a, p):
    if p == 2:
        return 1 if a % 2 == 1 else 0
    return pow(a % p, (p - 1) // 2, p)

def analyze_prime(p, d=2):
    period_P = period_pell_mod(p)
    period_D = period_D_mod(d, p)
    ratio = period_P / period_D if period_D > 0 else 0
    leg3 = legendre_symbol(3, p)
    leg5 = legendre_symbol(5, p)
    max_k = period_P * 4 + 20
    P = [0, 1]
    for _ in range(2, max_k + 1):
        P.append((2 * P[-1] + P[-2]) % p)
    D = [(x * x - d) % p for x in P]
    cycle_D = find_cycle_final(D)
    return {
        'period_P': period_P,
        'period_D': period_D,
        'ratio': ratio,
        'leg3': leg3,
        'leg5': leg5,
        'cycle_D': cycle_D[:10] if len(cycle_D) > 10 else cycle_D,
    }

def scan_primes(p_list, d=2):
    print(f"d={d}")
    print("p\tperiod_P\tperiod_D\tratio\t(3/p)\t(5/p)\tcycle_D")
    for p in p_list:
        res = analyze_prime(p, d)
        leg3_str = "1" if res['leg3'] == 1 else "-1" if res['leg3'] == p - 1 else "0"
        leg5_str = "1" if res['leg5'] == 1 else "-1" if res['leg5'] == p - 1 else "0"
        cycle_str = str(res['cycle_D']) if len(res['cycle_D']) <= 10 else f"[{len(res['cycle_D'])} values]"
        print(f"{p}\t{res['period_P']}\t\t{res['period_D']}\t\t{res['ratio']:.2f}\t{leg3_str}\t{leg5_str}\t{cycle_str}")

def main():
    try:
        primes = [p for p in range(2, 101) if all(p % d != 0 for d in range(2, int(p**0.5) + 1))]
        scan_primes(primes, d=2)
    except Exception as e:
        print("ERREUR:", e)
        sys.exit(1)

if __name__ == "__main__":
    main()