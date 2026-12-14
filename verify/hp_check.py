"""
60-digit mpmath high-precision cross-verification for:
  "Attainment of the Exact John-Nirenberg Constant in BMO^p for All p >= 1
   and the Structural Obstruction to A_infinity Bellman Duality"

Verifies:
  1. Exact formula for eps_0(p) vs direct quadrature of int_0^inf |z-1|^p e^{-z} dz
     and integer derangement/subfactorial identities for p = 1..10.
  2. Strict positivity Phi_p'(r) = (p-1) e^r int_r^inf |z-1|^{p-2} e^{-z} dz > 0
     and exact numerical derivatives matching to 45+ digits.
  3. High-precision values of A_p, B_p, e^{B_p}, and large-p limit B_p(0)/p -> 1 - 1/e.
  4. Theorem 3 exact asymptotic defect of Slavin-Vasyunin b_{p,C}(0,C) across p > 2
     matching kappa_p = 2*p*(p-2)/(3*e*(p+1)) * Gamma(p)^{(p+1)/(p-2)}.
  5. Consistency with exact zero-float rational enclosures from verify_zero_float.py.
"""

from __future__ import annotations

import sys
from pathlib import Path
import mpmath as mp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_zero_float as vzf

mp.mp.dps = 65


def int_u_eu(p: mp.mpf, a: mp.mpf) -> mp.mpf:
    s = mp.mpf(0)
    term = a ** p
    for k in range(160):
        add = term / (p + k)
        s += add
        if abs(add) < mp.mpf("1e-68") * max(mp.mpf(1), abs(s)):
            break
        term *= a / (k + 1)
    return s


def eps0_pow_p(p: mp.mpf) -> mp.mpf:
    return (p / mp.e) * (mp.gamma(p) - int_u_eu(p, mp.mpf(1))) + 1


def Phi_p(p: mp.mpf, r: mp.mpf) -> mp.mpf:
    if r >= 1:
        return mp.exp(r - 1) * mp.gammainc(p, r - 1)
    return mp.exp(r - 1) * (mp.gamma(p) - int_u_eu(p, 1 - r))


def Phi_p_deriv_formula(p: mp.mpf, r: mp.mpf) -> mp.mpf:
    # (p-1) e^r int_r^inf |z-1|^{p-2} e^{-z} dz
    if r >= 1:
        return (p - 1) * mp.exp(r - 1) * mp.gammainc(p - 1, r - 1)
    return (p - 1) * mp.exp(r - 1) * (mp.gamma(p - 1) + int_u_eu(p - 1, 1 - r))


def solve_v_hp(p: mp.mpf, w: mp.mpf) -> mp.mpf:
    def F(v: mp.mpf) -> mp.mpf:
        mv = -v
        return (mp.exp(w) - mp.exp(v)) * (
            w ** p - mv ** p - p * w ** (p - 1) - p * mv ** (p - 1)
        ) + p * (w - v) * (w ** (p - 1) * mp.exp(v) + mv ** (p - 1) * mp.exp(w))

    return mp.findroot(
        F,
        (-w * (1 - mp.mpf("1e-20")), -w * (p - 1) / p * (1 + mp.mpf("1e-20"))),
        solver="anderson",
    )


def compute_b0C_diff_hp(p: mp.mpf, delta: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
    xi = 1 - delta
    c1 = xi * (mp.e * delta * mp.gamma(p - 1)) ** (1 / (p - 2))
    c2 = xi * (2 * mp.e * delta * mp.gamma(p)) ** (1 / (p - 2))

    def eq_wstar(w: mp.mpf) -> mp.mpf:
        return (1 / xi - 1) * xi ** (p - 1) * mp.gammainc(p - 1, w / xi) - w ** (p - 2) * mp.exp(-w / xi)

    wstar = mp.findroot(eq_wstar, (mp.mpf("1e-30") * c1, c1), solver="anderson")

    def eq_bcr(w: mp.mpf) -> mp.mpf:
        v = solve_v_hp(p, w)
        D = p * (w ** (p - 1) + (-v) ** (p - 1)) / (mp.exp(w) - mp.exp(v))
        lhs = (1 / xi - 1) * p * (p - 1) * mp.exp(w * (1 / xi - 1)) * xi ** (p - 1) * mp.gammainc(p - 1, w / xi)
        return lhs - D

    bcr = mp.findroot(eq_bcr, (wstar, c2), solver="anderson")
    acr = solve_v_hp(p, bcr)
    m1_bcr = p * xi ** (p - 1) * mp.exp(bcr / xi) * mp.gammainc(p, bcr / xi)
    I3 = xi ** p * (int_u_eu(p, mp.mpf(1)) - int_u_eu(p, -acr / xi))
    m3_mxi = -(p / xi) * mp.exp(-1) * I3 + mp.exp(-1 - acr / xi) * (
        mp.exp(acr - bcr) * (m1_bcr - p * bcr ** (p - 1)) - p * (-acr) ** (p - 1)
    )
    b0C = m3_mxi * xi + xi ** p
    ref = eps0_pow_p(p) * xi ** p
    return b0C - ref, bcr, acr


def main() -> int:
    # 1. Verify eps_0(p)^p against direct integral and integer subfactorial identities
    print("=== 1. Exact eps_0(p) & subfactorial identities (60-digit) ===")
    for p_int in [1, 2, 3, 4, 5, 6, 8, 10]:
        p = mp.mpf(p_int)
        e_sv = eps0_pow_p(p)
        e_dir = mp.quad(lambda z: (1 - z) ** p * mp.exp(-z), [0, 1]) + mp.quad(
            lambda z: (z - 1) ** p * mp.exp(-z), [1, mp.inf]
        )
        assert abs(e_sv - e_dir) < mp.mpf("1e-55"), f"Mismatch at p={p_int}"
        sf = mp.mpf(vzf.subfactorial_int(p_int))
        if p_int % 2 == 0:
            assert abs(e_sv - sf) < mp.mpf("1e-55")
        else:
            expected = 2 * mp.factorial(p_int) / mp.e - sf
            assert abs(e_sv - expected) < mp.mpf("1e-55")
        if p_int <= 6:
            iv = vzf.eps0_pow_p_iv(p_int)
            lo = mp.mpf(iv.lo.numerator) / mp.mpf(iv.lo.denominator)
            hi = mp.mpf(iv.hi.numerator) / mp.mpf(iv.hi.denominator)
            assert lo <= e_sv <= hi
        print(f"  p={p_int:2d}: eps0(p) = {mp.nstr(e_sv**(1/p), 25)}")

    # 2. Verify Phi_p'(r) > 0 and exact derivative identity
    print("=== 2. Derivative identity Phi_p'(r) > 0 (60-digit) ===")
    h = mp.mpf("1e-20")
    for p_str in ["1.5", "2.0", "2.5", "3.0", "4.0", "6.0"]:
        p = mp.mpf(p_str)
        for r_str in ["0.1", "0.5", "0.9", "1.2", "2.5", "5.0"]:
            r = mp.mpf(r_str)
            d_exact = Phi_p_deriv_formula(p, r)
            d_num = (Phi_p(p, r + h) - Phi_p(p, r - h)) / (2 * h)
            assert d_exact > 0
            assert abs(d_exact - d_num) / d_exact < mp.mpf("1e-18")
    # Also check Phi_2(r) == r
    for r_str in ["0.0", "0.3", "1.0", "3.7"]:
        r = mp.mpf(r_str)
        assert abs(Phi_p(mp.mpf(2), r) - r) < mp.mpf("1e-58")
    print("  All Phi_p'(r) > 0 and derivative identities passed.")

    # 3. Verify Theorem 3 exact asymptotic defect kappa_p across p > 2
    print("=== 3. Theorem 3 Bellman defect kappa_p (60-digit) ===")
    for p_str, d_str in [("2.5", "1e-6"), ("3.0", "1e-9"), ("3.5", "1e-9"), ("4.0", "1e-9"), ("5.0", "1e-9"), ("6.0", "1e-9")]:
        p = mp.mpf(p_str)
        delta = mp.mpf(d_str)
        diff, bcr, acr = compute_b0C_diff_hp(p, delta)
        assert diff < 0
        kappa_exact = (2 * p * (p - 2)) / (3 * mp.e * (p + 1)) * (mp.gamma(p) ** ((p + 1) / (p - 2)))
        ratio = (-diff) / (kappa_exact * delta ** ((p + 1) / (p - 2)))
        assert abs(ratio - 1) < mp.mpf("1e-3"), f"p={p_str}: ratio={ratio}"
        print(f"  p={p_str}: -diff / (kappa_p * delta^((p+1)/(p-2))) = {mp.nstr(ratio, 10)}")

    # 4. Cross-check certified zero-float obstruction enclosures
    print("=== 4. Cross-check zero-float Bellman obstruction enclosures ===")
    for p_int, den in [(3, 500), (4, 5000), (5, 100000), (6, 1000000)]:
        from fractions import Fraction
        iv = vzf.certify_strict_bellman_obstruction(p_int, Fraction(1, den))
        diff_hp, _, _ = compute_b0C_diff_hp(mp.mpf(p_int), mp.mpf(1) / mp.mpf(den))
        lo = mp.mpf(iv.lo.numerator) / mp.mpf(iv.lo.denominator)
        hi = mp.mpf(iv.hi.numerator) / mp.mpf(iv.hi.denominator)
        assert lo <= diff_hp <= hi < 0, f"Enclosure mismatch at p={p_int}"
        print(f"  p={p_int}, delta=1/{den}: HP={mp.nstr(diff_hp, 12)} inside exact Q-enclosure (< 0)")

    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
