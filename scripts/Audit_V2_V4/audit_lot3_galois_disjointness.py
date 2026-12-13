#!/usr/bin/env python3
"""
Audit symbolique et deterministe du Lot 3 (pell_norm_forms).
Strictement zero virgule flottante : uniquement int et fractions.Fraction.
"""

from fractions import Fraction
from math import gcd


# ============================================================================
# 1. Algebre exacte Q(zeta_48) = Q[z] / (z^16 - z^8 + 1), contenant Q(zeta_16)
#    (via zeta_16 = z^3) et Q(zeta_24) (via zeta_24 = z^2).
# ============================================================================

def cyc48_reduce(coeffs):
    """Reduit un polynome en z modulo Phi_48(z) = z^16 - z^8 + 1."""
    res = [Fraction(c) for c in coeffs]
    while len(res) < 16:
        res.append(Fraction(0))
    for deg in range(len(res) - 1, 15, -1):
        c = res[deg]
        if c != 0:
            # z^16 = z^8 - 1 => z^deg = z^(deg-8) - z^(deg-16)
            res[deg - 8] += c
            res[deg - 16] -= c
        res.pop()
    return tuple(res)


def cyc48_zero():
    return tuple(Fraction(0) for _ in range(16))


def cyc48_const(q):
    v = [Fraction(0)] * 16
    v[0] = Fraction(q)
    return tuple(v)


def cyc48_zpow(k):
    k_mod = k % 48
    coeffs = [Fraction(0)] * (k_mod + 1)
    coeffs[k_mod] = Fraction(1)
    return cyc48_reduce(coeffs)


def cyc48_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def cyc48_sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cyc48_neg(a):
    return tuple(-x for x in a)


def cyc48_mul(a, b):
    prod = [Fraction(0)] * 31
    for i, ca in enumerate(a):
        if ca != 0:
            for j, cb in enumerate(b):
                if cb != 0:
                    prod[i + j] += ca * cb
    return cyc48_reduce(prod)


def cyc48_pow(a, e):
    res = cyc48_const(1)
    base = a
    n = e
    while n > 0:
        if n & 1:
            res = cyc48_mul(res, base)
        base = cyc48_mul(base, base)
        n >>= 1
    return res


def cyc48_galois(a, r):
    """Applique l'automorphisme z |-> z^r pour gcd(r, 48) = 1."""
    assert gcd(r, 48) == 1
    acc = cyc48_zero()
    for i, c in enumerate(a):
        if c != 0:
            term = tuple(c * x for x in cyc48_zpow(i * r))
            acc = cyc48_add(acc, term)
    return acc


# Extension quadratique B_{4,1} = Q(zeta_48)[y] / (y^2 - 5), dim_Q = 32
def b41_make(a0, a1=None):
    return (a0, cyc48_zero() if a1 is None else a1)


def b41_add(u, v):
    return (cyc48_add(u[0], v[0]), cyc48_add(u[1], v[1]))


def b41_sub(u, v):
    return (cyc48_sub(u[0], v[0]), cyc48_sub(u[1], v[1]))


def b41_neg(u):
    return (cyc48_neg(u[0]), cyc48_neg(u[1]))


def b41_mul(u, v):
    # (u0 + u1*y)(v0 + v1*y) = (u0*v0 + 5*u1*v1) + (u0*v1 + u1*v0)*y
    five_u1v1 = tuple(Fraction(5) * x for x in cyc48_mul(u[1], v[1]))
    real_part = cyc48_add(cyc48_mul(u[0], v[0]), five_u1v1)
    y_part = cyc48_add(cyc48_mul(u[0], v[1]), cyc48_mul(u[1], v[0]))
    return (real_part, y_part)


def b41_pow(u, e):
    res = b41_make(cyc48_const(1))
    base = u
    n = e
    while n > 0:
        if n & 1:
            res = b41_mul(res, base)
        base = b41_mul(base, base)
        n >>= 1
    return res


def b41_galois(u, r, tau5):
    """Automorphisme (sigma_r, tau_5) de Gal(B_{4,1} / Q)."""
    assert tau5 in (-1, 1)
    g0 = cyc48_galois(u[0], r)
    g1 = cyc48_galois(u[1], r)
    if tau5 == -1:
        g1 = cyc48_neg(g1)
    return (g0, g1)


def audit_sous_lot_3a():
    print("=== [SOUS-LOT 3A] Cloture galoisienne et identites dans B_{4,1} = Q(zeta_48, sqrt(5)) ===")
    ONE = b41_make(cyc48_const(1))
    TWO = b41_make(cyc48_const(2))
    THREE = b41_make(cyc48_const(3))
    MINUS_ONE = b41_make(cyc48_const(-1))

    # Sous-racines de l'unite : zeta_24 = z^2, zeta_16 = z^3, zeta_12 = z^4, zeta_8 = z^6
    u8 = b41_make(cyc48_add(cyc48_zpow(6), cyc48_zpow(-6)))    # sqrt(2)
    u12 = b41_make(cyc48_add(cyc48_zpow(4), cyc48_zpow(-4)))   # sqrt(3)
    u16 = b41_make(cyc48_add(cyc48_zpow(3), cyc48_zpow(-3)))   # zeta_16 + zeta_16^-1
    xi = b41_make(cyc48_add(cyc48_zpow(2), cyc48_zpow(-2)))    # zeta_24 + zeta_24^-1
    sqrt5 = b41_make(cyc48_zero(), cyc48_const(1))

    eps = b41_add(ONE, u8)                                     # 1 + sqrt(2)
    eps_inv = b41_sub(u8, ONE)                                 # sqrt(2) - 1
    eps3 = b41_add(TWO, u12)                                   # 2 + sqrt(3)
    eps3_inv = b41_sub(TWO, u12)                               # 2 - sqrt(3)
    phi = b41_make(cyc48_const(Fraction(1, 2)), cyc48_const(Fraction(1, 2)))
    phi_inv = b41_make(cyc48_const(Fraction(-1, 2)), cyc48_const(Fraction(1, 2)))

    # Verification des identites fondamentales et de petit niveau (Remarque 6)
    assert b41_pow(u8, 2) == TWO
    assert b41_pow(u12, 2) == THREE
    assert b41_pow(sqrt5, 2) == b41_make(cyc48_const(5))
    assert b41_mul(xi, u8) == b41_add(ONE, u12)                # xi = (1 + sqrt(3))/sqrt(2)
    assert b41_pow(xi, 2) == eps3                              # xi^2 = eps_3
    assert b41_add(b41_sub(b41_pow(xi, 4), b41_mul(b41_make(cyc48_const(4)), b41_pow(xi, 2))), ONE) == b41_make(cyc48_zero())
    assert b41_pow(u16, 2) == b41_mul(u8, eps)                 # u_16^2 = sqrt(2)*eps
    assert b41_pow(u16, 4) == b41_mul(TWO, b41_pow(eps, 2))    # u_16^4 = 2*eps^2
    assert b41_pow(phi, 3) == b41_add(TWO, sqrt5)              # phi^3 = 2 + sqrt(5)

    # Orbites galoisiennes exactes sous les 32 automorphismes de Gal(B_{4,1} / Q)
    units_48 = [r for r in range(1, 48) if gcd(r, 48) == 1]
    assert len(units_48) == 16

    orb_eps = set()
    orb_eps3 = set()
    orb_xi = set()
    orb_phi = set()
    for r in units_48:
        for tau5 in (1, -1):
            orb_eps.add(b41_galois(eps, r, tau5))
            orb_eps3.add(b41_galois(eps3, r, tau5))
            orb_xi.add(b41_galois(xi, r, tau5))
            orb_phi.add(b41_galois(phi, r, tau5))

    assert orb_eps == {eps, b41_neg(eps_inv)}
    assert orb_eps3 == {eps3, eps3_inv}
    assert orb_xi == {xi, b41_neg(xi), b41_galois(xi, 5, 1), b41_neg(b41_galois(xi, 5, 1))}
    assert b41_mul(xi, b41_galois(xi, 5, 1)) == ONE            # sigma_5(xi) = +xi^-1
    assert orb_phi == {phi, b41_neg(phi_inv)}

    # Racines de -1 dans B_{4,1} (a = 4) : (-1)^(1/2^r) presente pour r <= 3, absente pour r = 4
    zeta16 = b41_make(cyc48_zpow(3))
    assert b41_pow(zeta16, 8) == MINUS_ONE                     # r = 3 => a = 4 = r + 1 suffit

    print("  [OK] Identites u8^2=2, xi=zeta_24+zeta_24^-1, xi^2=eps3, u16^4=2*eps^2 : EXACTES.")
    print("  [OK] Orbites sur Q : eps -> {eps, -eps^-1}, phi -> {phi, -phi^-1}, eps3 -> {eps3, +eps3^-1}, xi -> {+-xi^+-1}.")
    print("  [OK] Decalage galoisien 2-adique : (zeta_16)^(2^3) = -1 dans B_{4,1} (a = r + 1).")


# ============================================================================
# 2. Certificats temoins finis modulo p == 1 (mod 240) totalement decomposes
#    dans B_{4,1} = Q(zeta_48, sqrt(5)), prouvant W_2 \cap (B_{4,1}^x)^2 = W_2^2
#    et W_3 \cap (B_{4,1}^x)^3 = W_3^3.
# ============================================================================

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def split_roots_mod_p(p):
    """Extrait des racines exactes (zeta_48, sqrt2, sqrt3, sqrt5) dans F_p^x pour p == 1 (mod 240)."""
    assert (p - 1) % 240 == 0
    z48 = None
    z5 = None
    for g in range(2, p):
        if z48 is None:
            cand = pow(g, (p - 1) // 48, p)
            if pow(cand, 24, p) == p - 1 and (pow(cand, 16, p) - pow(cand, 8, p) + 1) % p == 0:
                z48 = cand
        if z5 is None:
            cand5 = pow(g, (p - 1) // 5, p)
            if cand5 != 1:
                z5 = cand5
        if z48 is not None and z5 is not None:
            break
    assert z48 is not None and z5 is not None
    inv_z48 = pow(z48, 47, p)
    s2 = (pow(z48, 6, p) + pow(inv_z48, 6, p)) % p
    s3 = (pow(z48, 4, p) + pow(inv_z48, 4, p)) % p
    xi_p = (pow(z48, 2, p) + pow(inv_z48, 2, p)) % p
    s5 = (z5 + pow(z5, 4, p) - pow(z5, 2, p) - pow(z5, 3, p)) % p
    assert (s2 * s2) % p == 2
    assert (s3 * s3) % p == 3
    assert (s5 * s5) % p == 5
    assert (xi_p * s2) % p == (1 + s3) % p
    return s2, s3, s5, xi_p


def audit_witness_certificates():
    print("\n=== [SOUS-LOT 3B] Certificats temoins finis sur B_{4,1} (p == 1 mod 240) ===")
    w2_exponents = [(e1, e2, e3) for e1 in (0, 1) for e2 in (0, 1) for e3 in (0, 1) if (e1, e2, e3) != (0, 0, 0)]
    w3_exponents = [(c1, c2, c3) for c1 in (0, 1, 2) for c2 in (0, 1, 2) for c3 in (0, 1, 2) if (c1, c2, c3) != (0, 0, 0)]

    witness_w2 = {}
    witness_w3 = {}
    split_primes_checked = 0

    for p in range(241, 60000, 240):
        if not is_prime(p):
            continue
        split_primes_checked += 1
        s2, s3, s5, xi_p = split_roots_mod_p(p)
        inv2 = (p + 1) // 2
        eps_p = (1 + s2) % p
        eps3_p = (2 + s3) % p
        phi_p = ((1 + s5) * inv2) % p

        # Controle negatif : 2 et 2*eps^2 DOIVENT toujours etre des carres dans B_{4,1}
        assert pow(2, (p - 1) // 2, p) == 1
        assert pow((2 * eps_p * eps_p) % p, (p - 1) // 4, p) == 1

        for tup in w2_exponents:
            if tup not in witness_w2:
                val = (pow(eps_p, tup[0], p) * pow(xi_p, tup[1], p) * pow(phi_p, tup[2], p)) % p
                if pow(val, (p - 1) // 2, p) == p - 1:
                    witness_w2[tup] = p

        for tup in w3_exponents:
            if tup not in witness_w3:
                val = (pow(eps_p, tup[0], p) * pow(eps3_p, tup[1], p) * pow(phi_p, tup[2], p)) % p
                if pow(val, (p - 1) // 3, p) != 1:
                    witness_w3[tup] = p

    assert len(witness_w2) == 7, f"Manque temoin W2: {7 - len(witness_w2)}"
    assert len(witness_w3) == 26, f"Manque temoin W3: {26 - len(witness_w3)}"

    print(f"  [OK] {split_primes_checked} premiers p == 1 (mod 240) testes : 2 est toujours carre et 2*eps^2 toujours puissance 4-ieme.")
    print("  [OK] Certificats de non-carre dans B_{4,1} obtenus pour les 7/7 classes de W_2 \\ W_2^2 :")
    for tup, wp in sorted(witness_w2.items()):
        print(f"       eps^{tup[0]} * xi^{tup[1]} * phi^{tup[2]} -> non-carre certifie en p = {wp}")
    print(f"  [OK] Certificats de non-cube dans B_{{4,1}} obtenus pour les 26/26 classes de W_3 \\ W_3^3 "
          f"(max p temoin = {max(witness_w3.values())}).")


# ============================================================================
# 3. Sommes sur reseau 2D en arithmetique rationnelle exacte (Sous-lot 3C)
# ============================================================================

def audit_sous_lot_3c_constants():
    print("\n=== [SOUS-LOT 3C] Verification rationnelle exacte de l'Hypothese 1, kappa_O et kappa_inter ===")
    A_MAX = 60
    B_MAX = 60

    u_trunc = Fraction(0)
    j1_trunc = Fraction(0)
    for a in range(3, A_MAX + 1):
        w_s = Fraction(1, 2 ** (a - 2))
        io_a = Fraction(1, 6) + Fraction(16, 3) * Fraction(1, 4 ** a)
        j_a = Fraction(1, 28) + Fraction(96, 7) * Fraction(1, 8 ** a)
        u_trunc += w_s * io_a
        j1_trunc += w_s * j_a

    w_trunc = Fraction(0)
    j3_plus_trunc = Fraction(0)
    for b in range(1, B_MAX + 1):
        w_s3 = Fraction(2, 3 ** b)
        i3o_b = Fraction(3, 4) + Fraction(1, 4) * Fraction(1, 9 ** b)
        j3_b = Fraction(29, 39) + Fraction(12, 13) * Fraction(1, 27 ** b)
        w_trunc += w_s3 * i3o_b
        j3_plus_trunc += w_s3 * j3_b

    u_exact = Fraction(3, 14)
    w_exact = Fraction(10, 13)
    j1_exact = Fraction(1, 20)
    j3_plus_exact = Fraction(23, 30)

    tol = Fraction(1, 10 ** 15)
    assert abs(u_trunc - u_exact) < tol
    assert abs(w_trunc - w_exact) < tol
    assert abs(j1_trunc - j1_exact) < tol
    assert abs(j3_plus_trunc - j3_plus_exact) < tol

    f2_odd = Fraction(1, 2) * (1 + u_exact)
    f3_odd = Fraction(1, 2) * (1 + w_exact)
    p_c2_c3 = Fraction(1, 2) * (1 + u_exact * w_exact)
    kappa_O = p_c2_c3 / (f2_odd * f3_odd)

    f2_inter = Fraction(1, 2) * (1 + j1_exact)
    j3_marginal = Fraction(1, 2) + Fraction(29, 78) + Fraction(3, 260)
    p_inter_23 = Fraction(1, 2) * (1 + j1_exact * j3_plus_exact)
    kappa_inter = p_inter_23 / (f2_inter * j3_marginal)

    assert f2_odd == Fraction(17, 28)
    assert f3_odd == Fraction(23, 26)
    assert p_c2_c3 == Fraction(53, 91)
    assert kappa_O == Fraction(424, 391)

    assert f2_inter == Fraction(21, 40)
    assert j3_marginal == Fraction(53, 60)
    assert Fraction(1, 2) * (1 + j3_plus_exact) == j3_marginal
    assert p_inter_23 == Fraction(623, 1200)
    assert kappa_inter == Fraction(178, 159)

    print(f"  [OK] P(C_2 ^ C_3 | +1) = {u_exact} * {w_exact} = {u_exact * w_exact} => P(C_2 ^ C_3) = {p_c2_c3}")
    print(f"  [OK] kappa_O = ({p_c2_c3}) / ({f2_odd} * {f3_odd}) = {kappa_O}")
    print(f"  [OK] j_3^(+1) = {j3_plus_exact} => j_3 = 1/2 + 29/78 + 3/260 = {j3_marginal}")
    print(f"  [OK] P(E_2^O_2^E_3^O_3 | triple) = {p_inter_23} => kappa_inter = {kappa_inter}")
    print("  [OK] Accord sommes tronquees (A=B=60) vs formes fermees : < 10^-15 en Fraction exacte.")


if __name__ == "__main__":
    audit_sous_lot_3a()
    audit_witness_certificates()
    audit_sous_lot_3c_constants()
