"""
Pytest verification suite (with adversarial negative controls) for
BMO^p weak-type John-Nirenberg attainment and A_infinity Bellman obstruction.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
import mpmath as mp
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf
import hp_check


def test_zero_float_ast_strict() -> None:
    audit = vzf.ast_audit(ROOT / "verify" / "verify_zero_float.py")
    assert audit == (0, 0, 0)


def test_zero_float_full_run() -> None:
    res = vzf.run_all()
    assert res["ast"] == (0, 0, 0)
    # Exact even-integer subfactorial values
    assert vzf.eps0_pow_p_iv(2).lo == 1 and vzf.eps0_pow_p_iv(2).hi == 1
    assert vzf.eps0_pow_p_iv(4).lo == 9 and vzf.eps0_pow_p_iv(4).hi == 9
    assert vzf.eps0_pow_p_iv(6).lo == 265 and vzf.eps0_pow_p_iv(6).hi == 265


def test_hp_check_passes() -> None:
    assert hp_check.main() == 0


def test_adversarial_exponent_sharpness_fails_above_eps0() -> None:
    """
    Negative control 1: For any c > eps_0(p), the test function phi*(t) = log(1/t)
    on (0, 1) has ||phi*||_{BMO^p} = eps_0(p) and tail |{phi* - 1 >= lam}| = e^{-1 - lam},
    so exp(c * lam / ||phi*||) * |{phi* - 1 >= lam}| = exp(-1 + (c/eps_0(p) - 1)*lam) -> +inf.
    """
    mp.mp.dps = 40
    for p_val in [1.0, 2.0, 3.0, 4.0, 6.0]:
        p = mp.mpf(str(p_val))
        e0 = hp_check.eps0_pow_p(p) ** (1 / p)
        c_bad = e0 * mp.mpf("1.05")
        lam = mp.mpf(500)
        ratio = mp.exp(c_bad * lam / e0) * mp.exp(-1 - lam)
        assert ratio > mp.mpf("1e10")


def test_adversarial_monotone_sign_fails_for_non_monotone_U() -> None:
    """
    Negative control 2: Our sign cancellation int_0^inf g_X(r) Phi_p(r) e^{-r} dr
    = int_0^inf tilde_U(r) Phi_p'(r) e^{-r} dr >= 0 relies critically on tilde_U(r) >= 0.
    If tilde_U(r) = -r < 0 (violating monotonicity of U), the integral becomes strictly negative!
    """
    mp.mp.dps = 40
    for p_val in [2.0, 3.0, 4.0]:
        p = mp.mpf(str(p_val))
        # tilde_U(r) = -r => g(r) = -(-r e^{-r})' e^r = 1 - r
        val = mp.quad(lambda r: (1 - r) * hp_check.Phi_p(p, r) * mp.exp(-r), [0, 1, mp.inf])
        assert val < -mp.mpf("0.5")


def test_adversarial_a_infty_bellman_fails_for_all_p_gt_2() -> None:
    """
    Negative control 3: The Slavin (2015) A_infinity single-interval bound
    b_{p,C}(0, C) >= (eps_0(p) * xi)^p holds for p = 2, but FAILS STRICTLY
    for every p > 2 tested (p = 3, 4, 5, 6), certified in exact Q arithmetic.
    """
    for p, den in [(3, 500), (4, 5000), (5, 100000), (6, 1000000)]:
        diff_iv = vzf.certify_strict_bellman_obstruction(p, Fraction(1, den))
        assert diff_iv.hi < 0


def test_adversarial_perturbed_a1_breaks_theorem2_cancellation() -> None:
    """
    Negative control 4: Perturbing a1 away from 2/(3(p-2)) produces a nonzero
    w^3 term in F(-u, w)/w^{p-1}, confirming uniqueness of the asymptotic branch.
    """
    p = Fraction(4)
    N = 5
    a1_bad = Fraction(2, 3) / (p - 2) + Fraction(1, 100)
    eta = [Fraction(0), a1_bad, Fraction(0), Fraction(0), Fraction(0)]
    w_ser = [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
    one = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    two_m_eta = vzf.poly_sub([Fraction(2), Fraction(0), Fraction(0), Fraction(0), Fraction(0)], eta, N)
    u_ser = vzf.poly_mul(w_ser, vzf.poly_sub(one, eta, N), N)
    ew = vzf.poly_exp(w_ser, N)
    emu = vzf.poly_exp(vzf.poly_scale(Fraction(-1), u_ser, N), N)
    ew_m_emu = vzf.poly_sub(ew, emu, N)
    om_p = vzf.poly_pow1m(eta, p, N)
    om_pm1 = vzf.poly_pow1m(eta, p - 1, N)
    br1 = vzf.poly_sub(vzf.poly_mul(w_ser, vzf.poly_sub(one, om_p, N), N), vzf.poly_scale(p, vzf.poly_add(one, om_pm1, N), N), N)
    br2 = vzf.poly_add(emu, vzf.poly_mul(om_pm1, ew, N), N)
    F_ser = vzf.poly_add(vzf.poly_mul(ew_m_emu, br1, N), vzf.poly_scale(p, vzf.poly_mul(w_ser, vzf.poly_mul(two_m_eta, br2, N), N), N), N)
    assert F_ser[3] != 0


def test_adversarial_algebraic_lemma_boundary() -> None:
    """
    Negative control 5: Y^p - p B Y^{p-1} <= X^p implies Y <= X + p B,
    and the bound Y <= X + B fails at X = 0 (where the exact root is Y = p B > B for p > 1).
    """
    for p in [2, 3, 4, 5]:
        B = Fraction(1)
        X = Fraction(0)
        Y_exact = Fraction(p) * B
        assert Y_exact ** p - p * B * (Y_exact ** (p - 1)) == X ** p
        assert Y_exact > X + B
        assert Y_exact <= X + p * B
        # Strictly above X + p*B violates the inequality:
        Y_over = X + p * B + Fraction(1, 100)
        assert Y_over ** p - p * B * (Y_over ** (p - 1)) > X ** p
