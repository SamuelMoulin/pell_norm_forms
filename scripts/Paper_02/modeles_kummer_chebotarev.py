import sys

def prob_intersection():
    def P_s2(s):
        if s == 1:
            return 0.5
        if s == 2:
            return 0.0
        if s >= 3:
            return 2.0 ** (1 - s)
        return 0.0

    def P_a_eps(a, s):
        if a < 0 or a > s:
            return 0.0
        if a < s:
            return 2.0 ** (-a - 1)
        else:
            return 2.0 ** (-s)

    def P_a_phi(a, s, chi5):
        if a < 0 or a > s:
            return 0.0
        if a < s:
            return 2.0 ** (-a - 1)
        else:
            return 2.0 ** (-s)

    def P_a_eps3(a, s, chi3):
        if chi3 == 1:
            if a < 1 or a > s:
                return 0.0
            if a < s:
                return 2.0 ** (-a)
            else:
                return 2.0 ** (-(s - 1))
        else:
            if a == 0:
                return 1.0
            else:
                return 0.0

    prob = 0.0
    for s2 in range(1, 21):
        ps = P_s2(s2)
        if ps == 0:
            continue
        for chi3 in [1, -1]:
            for chi5 in [1, -1]:
                p_chi = 0.25
                for a_eps in range(0, s2 + 1):
                    pae = P_a_eps(a_eps, s2)
                    if pae == 0:
                        continue
                    for a_phi in range(0, s2 + 1):
                        paph = P_a_phi(a_phi, s2, chi5)
                        if paph == 0:
                            continue
                        for a_eps3 in range(0, s2 + 1):
                            pae3 = P_a_eps3(a_eps3, s2, chi3)
                            if pae3 == 0:
                                continue
                            pair_ok = (a_phi >= min(s2 - 1, a_eps + 1))
                            if s2 == 1:
                                impair_ok = (a_eps3 >= a_eps)
                            else:
                                impair_ok = (a_eps3 >= a_eps + 1)
                            if pair_ok and impair_ok:
                                prob += ps * p_chi * pae * paph * pae3
    return prob

def main():
    try:
        print(prob_intersection())
    except Exception as e:
        print("ERREUR:", e)
        sys.exit(1)

if __name__ == "__main__":
    main()