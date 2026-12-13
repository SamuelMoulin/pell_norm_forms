#!/usr/bin/env python3
"""
audit_table2_10e11.py — Reproducible derivation & verification of Table 2 of P02
(10^11 joint subgroup-parity cross-validation on (2/p)=(3/p)=(5/p)=1).

Strictly zero floating-point operations: uses only int and fractions.Fraction.
1. Verifies deterministically (0 disagreements) across all triple-split primes
   p < 200,000 that the exact C observables (P_+, M_+) of pell_orbits_v3.c
   coincide with the Kummer valuation conditions, and that on p == 7 (mod 8)
   the Tonelli-Shanks principal root s_5 = 5^((p+1)/4) mod p enforces
   v_2(ind_p(2 + s_5)) = 1 iff p == 4 (mod 5) (and 0 iff p == 1 (mod 5)).
2. Verifies algebraically in Q the level-e 2-adic polynomials p_P(e), p_M(e),
   p_PM(e), p_T2(e) for 3 <= e <= 30 and their deconditioned values
   6/7, 75/112, 31/48, 55/192 on p == 1 (mod 24).
3. Evaluates Lambda_7 and N_7 in 10^24 integer fixed-point arithmetic over all
   primes 7 <= l <= 5,000,000 and reproduces the exact closed-form predictions
   in Q[Lambda_7, N_7] for Types 0..3 (and lateral strata MAT_-1_1, MAT_1_-1)
   against matrice_complete.txt (N = 514,742,484).
"""

from fractions import Fraction
from math import isqrt


def fmt_dec(q: Fraction, digits: int = 6) -> str:
    scale = 10 ** digits
    neg = q < 0
    val = -q if neg else q
    n = (val.numerator * scale + val.denominator // 2) // val.denominator
    ip, fp = divmod(n, scale)
    s = f"{ip}.{fp:0{digits}d}"
    return ("-" + s) if (neg and n > 0) else s


def z_score_centi(emp_cnt: int, n_tot: int, pred: Fraction) -> str:
    """Computes (emp - pred) / sqrt(pred*(1-pred)/N) in 0.01 SE integer fixed-point."""
    diff = Fraction(emp_cnt, n_tot) - pred
    neg = diff < 0
    adiff = -diff if neg else diff
    var_p = pred * (1 - pred)
    z2_scaled = (adiff * adiff * n_tot * (10 ** 8)) // var_p
    z_100 = (isqrt(int(z2_scaled)) + 50) // 100
    ip, fp = divmod(z_100, 100)
    sign = "-" if (neg and z_100 > 0) else "+"
    return f"{sign}{ip}.{fp:02d} SE"


def v_l(n: int, l: int) -> int:
    c = 0
    while n % l == 0:
        n //= l
        c += 1
    return c


def tonelli_c(n: int, p: int) -> int:
    """Exact mirror of tonelli_shanks() in pell_orbits_v3.c."""
    if (p & 7) == 7:
        return pow(n, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) >> 1, p)
    while t != 0 and t != 1:
        i, t2 = 1, (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c = i, (b * b) % p
        t, r = (t * c) % p, (r * b) % p
    return r


def section_1_deterministic_detector_check():
    print("=== [1] DETERMINISTIC EQUIVALENCE OF pell_orbits_v3.c OBSERVABLES (p < 200,000) ===")
    limit = 200_000
    spf = [0] * (limit + 1)
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            if i * i <= limit:
                for j in range(i * i, limit + 1, i):
                    if spf[j] == 0:
                        spf[j] = i

    def mult_ord(x: int, p: int) -> int:
        o = tmp = p - 1
        while tmp > 1:
            q = spf[tmp]
            while tmp % q == 0:
                tmp //= q
            while o % q == 0 and pow(x, o // q, p) == 1:
                o //= q
        return o

    n_tri = 0
    n_mod8_7 = 0
    err_pm = 0
    err_lock7 = 0
    err_even_par = 0

    for p in range(7, limit):
        if spf[p] != p:
            continue
        if (p & 7) not in (1, 7) or p % 12 not in (1, 11) or p % 5 not in (1, 4):
            continue
        n_tri += 1
        eps = (1 + tonelli_c(2, p)) % p
        n_ord = mult_ord(eps, p)
        s3 = tonelli_c(3, p)
        s5 = tonelli_c(5, p)
        t0, t1 = (2 + s3) % p, (p - 2 + s3) % p
        t2, t3 = (2 + s5) % p, (p - 2 + s5) % p

        pf_c = (pow(t0, n_ord, p) == 1) or (pow(t1, n_ord, p) == 1)
        mf_c = (pow(t2, n_ord, p) == 1) or (pow(t3, n_ord, p) == 1)

        e = v_l(p - 1, 2)
        ie = (p - 1) // n_ord
        i3 = (p - 1) // mult_ord(t0, p)
        i5 = (p - 1) // mult_ord(t2, p)
        A, beta, gamma = v_l(ie, 2), v_l(i3, 2), v_l(i5, 2)
        ie_odd, i3_odd, i5_odd = ie >> A, i3 >> beta, i5 >> gamma

        pf_val = (i3_odd % ie_odd == 0) and (beta >= min(A, e - 1))
        mf_val = (i5_odd % ie_odd == 0) and (gamma >= A)
        if pf_c != pf_val or mf_c != mf_val:
            err_pm += 1

        if (p & 7) == 7:
            n_mod8_7 += 1
            expected_gamma = 1 if (p % 5 == 4) else 0
            if gamma != expected_gamma:
                err_lock7 += 1

        if pf_c and mf_c and (n_ord % 2 == 0):
            pi_p_c = 0 if pow(t1, n_ord >> 1, p) == 1 else 1
            pi_m_c = 0 if pow(t3, n_ord >> 1, p) == 1 else 1
            pi_m_zero_val = (gamma > A)
            if beta <= e - 2:
                pi_p_zero_val = (beta > A)
            elif beta == e - 1:
                pi_p_zero_val = True
            else:
                pi_p_zero_val = (A <= e - 2)
            if ((pi_p_c == 0) != pi_p_zero_val) or ((pi_m_c == 0) != pi_m_zero_val):
                err_even_par += 1

    assert err_pm == 0 and err_lock7 == 0 and err_even_par == 0
    print(f"  [OK] {n_tri} triple-split primes tested: 0 disagreements on (P_+, M_+) and even-order (pi_+, pi_-).")
    print(f"  [OK] {n_mod8_7} primes with p == 7 (mod 8): 0 exceptions to Tonelli-Shanks lock (gamma = 1 <=> p == 4 mod 5).")
    # Explicit witness p = 1031 == 23 (mod 24), 1 (mod 5) where 5-Sylow kills P_+:
    p_w = 1031
    assert p_w % 24 == 23 and p_w % 5 == 1
    ind_e_w = (p_w - 1) // mult_ord((1 + tonelli_c(2, p_w)) % p_w, p_w)
    ind_3_w = (p_w - 1) // mult_ord((2 + tonelli_c(3, p_w)) % p_w, p_w)
    assert ind_e_w == 5 and ind_3_w == 2
    print(f"  [OK] Witness p={p_w} (23 mod 24, 1 mod 5): ind_p(eps)={ind_e_w}, ind_p(eps_3)={ind_3_w} -> 5-Sylow blocks P_+ (explaining h_5=26/31).")


def section_2_exact_2adic_rates():
    print("\n=== [2] EXACT 2-ADIC RATIONAL POLYNOMIALS & DECONDITIONING ON p == 1 (mod 24) ===")

    def p_a(j: int, e: int) -> Fraction:
        return Fraction(1, 2 ** (j + 1)) if j < e else Fraction(1, 2 ** e)

    def p_b(j: int, e: int) -> Fraction:
        return Fraction(0) if j == 0 else (Fraction(1, 2 ** j) if j < e else Fraction(1, 2 ** (e - 1)))

    for e in range(3, 31):
        s_P = s_M = s_PM = s_T2 = Fraction(0)
        for A in range(e + 1):
            wA = p_a(A, e)
            for beta in range(1, e + 1):
                wB = p_b(beta, e)
                if beta >= min(A, e - 1):
                    s_P += wA * wB
            for gamma in range(e + 1):
                wG = p_a(gamma, e)
                if gamma >= A:
                    s_M += wA * wG
            for beta in range(1, e + 1):
                if beta < min(A, e - 1):
                    continue
                wB = p_b(beta, e)
                for gamma in range(A, e + 1):
                    w = wA * wB * p_a(gamma, e)
                    s_PM += w
                    if A <= e - 1:
                        km0 = (gamma > A)
                        kp0 = (beta > A) if beta <= e - 2 else (True if beta == e - 1 else (A <= e - 2))
                        if kp0 and km0:
                            s_T2 += w
                    else:
                        s_T2 += w * Fraction(1, 4)

        assert s_P == Fraction(5, 6) + Fraction(8, 3) * Fraction(1, 4 ** e)
        assert s_M == Fraction(2, 3) + Fraction(1, 3) * Fraction(1, 4 ** e)
        assert s_PM == Fraction(9, 14) + Fraction(20, 7) * Fraction(1, 8 ** e)
        assert s_T2 == Fraction(2, 7) + Fraction(5, 7) * Fraction(1, 8 ** e)

    sum4 = Fraction(1, 112)
    sum8 = Fraction(1, 960)
    r_P = Fraction(5, 6) + Fraction(8, 3) * sum4
    r_M = Fraction(2, 3) + Fraction(1, 3) * sum4
    r_PM = Fraction(9, 14) + Fraction(20, 7) * sum8
    r_T2 = Fraction(2, 7) + Fraction(5, 7) * sum8
    assert (r_P, r_M, r_PM, r_T2) == (Fraction(6, 7), Fraction(75, 112), Fraction(31, 48), Fraction(55, 192))
    print("  [OK] Closed-form polynomials verified identically for all 3 <= e <= 30.")
    print(f"  [OK] Deconditioned 2-adic rates on p == 1 (mod 24): P_+={r_P}, M_+={r_M}, P_+^M_+={r_PM}, Type2={r_T2}.")
    return r_P, r_M, r_PM, r_T2


def section_3_closed_form_table2(r_P: Fraction, r_M: Fraction, r_PM: Fraction, r_T2: Fraction):
    print("\n=== [3] CLOSED-FORM ASSEMBLY IN Q[Lambda_7, N_7] VS 10^11 SIEVE (matrice_complete.txt) ===")
    l_bound = 5_000_000
    sieve = bytearray([1]) * (l_bound + 1)
    for i in range(2, isqrt(l_bound) + 1):
        if sieve[i]:
            sieve[i * i:l_bound + 1:i] = bytearray(len(range(i * i, l_bound + 1, i)))

    scale = 10 ** 24
    lam7_s = scale
    nu7_s = scale
    for l in range(7, l_bound + 1, 2):
        if sieve[l]:
            dl = l * l * l - 1
            dn = (l - 1) * (l * l + 1)
            lam7_s = (lam7_s * (dl - l) + dl // 2) // dl
            nu7_s = (nu7_s * (dn - l) + dn // 2) // dn

    Lam7 = Fraction(lam7_s, scale)
    N7 = Fraction(nu7_s, scale)

    c_P = Fraction(1, 4) * 1 + Fraction(1, 4) * Fraction(26, 31) + Fraction(1, 2) * r_P * Fraction(10, 13) * Fraction(57, 62)
    c_M = Fraction(1, 4) * 1 + Fraction(1, 4) * Fraction(1, 2) * Fraction(26, 31) + Fraction(1, 2) * r_M * Fraction(38, 39) * Fraction(57, 62)
    c_PM = Fraction(1, 4) * 1 + Fraction(1, 4) * Fraction(1, 2) * Fraction(21, 26) + Fraction(1, 2) * r_PM * Fraction(23, 30) * Fraction(47, 52)
    c_T2 = Fraction(1, 4) * Fraction(1, 8) + Fraction(1, 2) * r_T2 * Fraction(23, 30) * Fraction(47, 52)
    c_T3 = c_PM - c_T2
    c_sum = c_P + c_M

    assert c_P == Fraction(8607, 11284)
    assert c_M == Fraction(59107, 90272)
    assert c_sum == Fraction(127963, 90272)
    assert c_PM == Fraction(86071, 149760)
    assert c_T2 == Fraction(15635, 119808)
    assert c_T3 == Fraction(88703, 199680)

    pred_T3 = c_T3 * N7
    pred_T1 = c_sum * Lam7 - 2 * c_PM * N7
    pred_T0 = 1 - c_sum * Lam7 + c_PM * N7
    pred_T2 = c_T2 * N7
    assert pred_T0 + pred_T1 + pred_T2 + pred_T3 == 1

    print(f"  Rational prefactors: P(P_+)=({c_P})*Lambda_7, P(M_+)=({c_M})*Lambda_7, P(P_+^M_+)=({c_PM})*N_7")
    print(f"  Closed forms: Type2=({c_T2})*N_7 [includes odd-order parity 1/4 [H]], Type3=({c_T3})*N_7, Type1=({c_sum})*Lambda_7 - ({2*c_PM})*N_7")

    n_tot = 514_742_484
    rows = [
        ("Type 3 (P_+ & M_+, mixed parities)", pred_T3, 216_170_550),
        ("Type 1 (P_+ xor M_+)",               pred_T1, 133_712_128),
        ("Type 0 (not P_+ & not M_+)",         pred_T0, 101_355_172),
        ("Type 2 (P_+ & M_+, pi_+=pi_-=0)",    pred_T2,  63_504_634),
    ]
    assert sum(r[2] for r in rows) == n_tot
    for label, pr, cnt in rows:
        emp = Fraction(cnt, n_tot)
        print(f"    {label:35s} | Pred={fmt_dec(pr, 6)} | Meas={fmt_dec(emp, 6)} ({cnt:11,d}) | {z_score_centi(cnt, n_tot, pr)}")

    pred_m1_1 = (
        Fraction(1, 4) * Fraction(38, 39)
        + Fraction(1, 4) * Fraction(1, 2) * Fraction(38, 39) * Fraction(26, 31)
        + Fraction(1, 2) * r_M * Fraction(57, 62)
    ) * Lam7
    pred_1_m1 = (Fraction(1, 2) * 1 + Fraction(1, 2) * r_P * Fraction(10, 13)) * Lam7
    n_m1_1 = 195_222_132 + 319_542_805
    n_1_m1 = 109_122_994 + 405_637_323
    print(f"    {'Lateral MAT_-1_1 (M_+ on L3=-1,L5=1)':35s} | Pred={fmt_dec(pred_m1_1, 6)} | Meas={fmt_dec(Fraction(319_542_805, n_m1_1), 6)} | {z_score_centi(319_542_805, n_m1_1, pred_m1_1)}")
    print(f"    {'Lateral MAT_1_-1 (P_+ on L3=1,L5=-1)':35s} | Pred={fmt_dec(pred_1_m1, 6)} | Meas={fmt_dec(Fraction(405_637_323, n_1_m1), 6)} | {z_score_centi(405_637_323, n_1_m1, pred_1_m1)}")


if __name__ == "__main__":
    section_1_deterministic_detector_check()
    rp, rm, rpm, rt2 = section_2_exact_2adic_rates()
    section_3_closed_form_table2(rp, rm, rpm, rt2)
