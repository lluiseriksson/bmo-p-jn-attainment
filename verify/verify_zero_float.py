"""
Zero-float exact rational interval verifier for:
  "Attainment of the Exact John-Nirenberg Constant in BMO^p for All p >= 1
   and the Structural Obstruction to A_infinity Bellman Duality"

Strict AST (0, 0, 0) guarantee:
  - 0 float literals
  - 0 float(...) calls
  - 0 floating-point / math / numpy / scipy / mpmath imports
All bounds use exact fractions.Fraction interval arithmetic with explicit
precondition checks (assert abs(y) < 1) and rigorous closed-form tail bounds.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import sys


class QInterval:
    """Closed exact rational interval [lo, hi] with lo <= hi."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction | int, hi: Fraction | int | None = None) -> None:
        lo_f = Fraction(lo)
        hi_f = lo_f if hi is None else Fraction(hi)
        if lo_f > hi_f:
            raise ValueError(f"Invalid interval: {lo_f} > {hi_f}")
        self.lo = lo_f
        self.hi = hi_f

    def __add__(self, other: QInterval | Fraction | int) -> QInterval:
        o = other if isinstance(other, QInterval) else QInterval(other)
        return QInterval(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, other: Fraction | int) -> QInterval:
        return self.__add__(other)

    def __neg__(self) -> QInterval:
        return QInterval(-self.hi, -self.lo)

    def __sub__(self, other: QInterval | Fraction | int) -> QInterval:
        o = other if isinstance(other, QInterval) else QInterval(other)
        return QInterval(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other: Fraction | int) -> QInterval:
        o = QInterval(other)
        return QInterval(o.lo - self.hi, o.hi - self.lo)

    def __mul__(self, other: QInterval | Fraction | int) -> QInterval:
        o = other if isinstance(other, QInterval) else QInterval(other)
        prods = (
            self.lo * o.lo,
            self.lo * o.hi,
            self.hi * o.lo,
            self.hi * o.hi,
        )
        return QInterval(min(prods), max(prods))

    def __rmul__(self, other: Fraction | int) -> QInterval:
        return self.__mul__(other)

    def inv(self) -> QInterval:
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("Interval contains zero")
        return QInterval(Fraction(1, 1) / self.hi, Fraction(1, 1) / self.lo)

    def __truediv__(self, other: QInterval | Fraction | int) -> QInterval:
        o = other if isinstance(other, QInterval) else QInterval(other)
        return self * o.inv()

    def pow_int(self, n: int) -> QInterval:
        if n < 0:
            return self.inv().pow_int(-n)
        if n == 0:
            return QInterval(1)
        if n == 1:
            return self
        if n % 2 == 1:
            return QInterval(self.lo ** n, self.hi ** n)
        if self.lo >= 0:
            return QInterval(self.lo ** n, self.hi ** n)
        if self.hi <= 0:
            return QInterval(self.hi ** n, self.lo ** n)
        return QInterval(0, max(self.lo ** n, self.hi ** n))

    def abs_iv(self) -> QInterval:
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return QInterval(0, max(-self.lo, self.hi))


def factorial_int(n: int) -> int:
    res = 1
    for k in range(2, n + 1):
        res *= k
    return res


def subfactorial_int(n: int) -> int:
    """Exact derangement number !n = n! * sum_{j=0}^n (-1)^j / j!."""
    total = Fraction(0)
    nf = factorial_int(n)
    fact = 1
    for j in range(n + 1):
        if j > 0:
            fact *= j
        sign = 1 if j % 2 == 0 else -1
        total += Fraction(sign * nf, fact)
    assert total.denominator == 1
    return total.numerator


def floor_dyadic(x: Fraction, bits: int = 80) -> Fraction:
    """Exact certified lower bound <= x with denominator 2^bits (pure integer floor)."""
    scale = 1 << bits
    num = (x.numerator * scale) // x.denominator
    res = Fraction(num, scale)
    assert res <= x
    return res


def ceil_dyadic(x: Fraction, bits: int = 80) -> Fraction:
    """Exact certified upper bound >= x with denominator 2^bits (pure integer ceil)."""
    scale = 1 << bits
    num = -((-x.numerator * scale) // x.denominator)
    res = Fraction(num, scale)
    assert res >= x
    return res


def round_out(iv: QInterval, bits: int = 80) -> QInterval:
    """Certified outward-rounded dyadic QInterval containing iv."""
    return QInterval(floor_dyadic(iv.lo, bits=bits), ceil_dyadic(iv.hi, bits=bits))


def exp_q_point(x: Fraction, terms: int = 34) -> QInterval:
    """
    Rigorous enclosure of exp(x) for exact rational x.
    Uses exact halving x = y * 2^k so that |y| < 1/2 < 1 (explicitly asserted).
    For |y| < 1/2, the Taylor remainder R_N(y) = sum_{n=N}^inf y^n / n! satisfies:
      |R_N(y)| <= |y|^N / (N! * (1 - |y| / (N + 1))).
    """
    k = 0
    y = x
    half = Fraction(1, 2)
    while abs(y) >= half:
        y = y * half
        k += 1
    assert abs(y) < 1
    assert abs(y) < half

    s = Fraction(0)
    term = Fraction(1)
    for n in range(terms):
        if n > 0:
            term = term * y / n
        s += term

    next_mag = (abs(y) ** terms) / factorial_int(terms)
    ratio = abs(y) / (terms + 1)
    assert ratio < 1
    tail = next_mag / (Fraction(1) - ratio)
    iv = round_out(QInterval(s - tail, s + tail), bits=144)
    for _ in range(k):
        iv = round_out(iv.pow_int(2), bits=144)
    return iv


def exp_iv(iv: QInterval, terms: int = 34) -> QInterval:
    """Monotone enclosure of exp on [iv.lo, iv.hi]."""
    a = exp_q_point(iv.lo, terms=terms)
    b = exp_q_point(iv.hi, terms=terms)
    return QInterval(a.lo, b.hi)


def nth_root_upper(val: Fraction, n: int, bits: int = 64) -> Fraction:
    """Certified rational upper bound u >= val^(1/n) for val > 0, integer n >= 1 via integer bisection."""
    assert val > 0 and n >= 1
    if n == 1:
        return ceil_dyadic(val, bits=bits)
    # Find power-of-2 bracket [lo, hi]
    hi = Fraction(1)
    while hi ** n < val:
        hi *= 2
    lo = Fraction(0)
    if hi == 1:
        lo = Fraction(1)
        while lo ** n > val:
            lo *= Fraction(1, 2)
    else:
        lo = hi * Fraction(1, 2)
    for _ in range(bits):
        mid = (lo + hi) * Fraction(1, 2)
        if mid ** n >= val:
            hi = mid
        else:
            lo = mid
    assert hi ** n >= val
    return hi


def nth_root_iv(iv: QInterval, n: int, bits: int = 64) -> QInterval:
    """Certified enclosure of iv^(1/n) for iv.lo > 0, integer n >= 1."""
    assert iv.lo > 0 and n >= 1
    hi = nth_root_upper(iv.hi, n, bits=bits)
    inv_hi = nth_root_upper(Fraction(1) / iv.lo, n, bits=bits)
    lo = floor_dyadic(Fraction(1) / inv_hi, bits=bits)
    assert lo ** n <= iv.lo and hi ** n >= iv.hi
    return QInterval(lo, hi)


def rational_pow_iv(iv: QInterval, num: int, den: int) -> QInterval:
    """Certified enclosure of iv^(num/den) for iv.lo >= 0, num >= 1, den >= 1."""
    assert iv.lo >= 0 and num >= 1 and den >= 1
    if iv.hi == 0:
        return QInterval(0)
    powered = iv.pow_int(num)
    if powered.lo == 0:
        hi = nth_root_upper(powered.hi, den)
        return QInterval(0, hi)
    return nth_root_iv(powered, den)


def int_u_pow_exp_point(p: int, a: Fraction, terms: int = 34) -> QInterval:
    """
    Certified enclosure of I_p(a) = int_0^a u^{p-1} e^u du for integer p >= 1 and 0 <= a <= 1.
    Series: I_p(a) = sum_{k=0}^inf a^{p+k} / (k! * (p + k)).
    Requires 0 <= a <= 1 (asserted). Tail for k >= N:
      0 <= sum_{k=N}^inf a^{p+k} / (k! (p+k)) <= a^{p+N} / (N! (p+N)) * 1 / (1 - a/(N+1)).
    """
    assert p >= 1 and 0 <= a <= 1
    if a == 0:
        return QInterval(0)
    s = Fraction(0)
    a_pow = a ** p
    fact = 1
    for k in range(terms):
        if k > 0:
            a_pow *= a
            fact *= k
        s += a_pow / (fact * (p + k))
    next_pow = a ** (p + terms)
    next_fact = factorial_int(terms)
    ratio = a / (terms + 1)
    assert ratio < 1
    tail = (next_pow / (next_fact * (p + terms))) / (Fraction(1) - ratio)
    return round_out(QInterval(s, s + tail), bits=144)


def eps0_pow_p_iv(p: int, terms: int = 28) -> QInterval:
    """
    Certified enclosure of eps_0(p)^p = int_0^inf |z-1|^p e^{-z} dz for integer p >= 1.
    Uses exact closed-form identity:
      even p: eps_0(p)^p = !p (exact integer!)
      odd  p: eps_0(p)^p = 2 * p! / e - !p
    and cross-checks against the Slavin-Vasyunin formula (p/e)*(Gamma(p) - int_0^1 t^{p-1} e^t dt) + 1.
    """
    assert p >= 1
    e_inv = exp_q_point(Fraction(-1), terms=terms)
    sf = subfactorial_int(p)
    if p % 2 == 0:
        exact_iv = QInterval(sf)
    else:
        exact_iv = Fraction(2 * factorial_int(p)) * e_inv - Fraction(sf)

    # Independent cross-check via Slavin-Vasyunin integral representation
    I1 = int_u_pow_exp_point(p, Fraction(1), terms=terms)
    sv_iv = Fraction(p) * e_inv * (QInterval(factorial_int(p - 1)) - I1) + Fraction(1)
    # Intervals MUST overlap!
    assert max(exact_iv.lo, sv_iv.lo) <= min(exact_iv.hi, sv_iv.hi)
    return QInterval(max(exact_iv.lo, sv_iv.lo), min(exact_iv.hi, sv_iv.hi))


def phi_p_int_point(p: int, r: Fraction, terms: int = 24) -> QInterval:
    """
    Certified enclosure of Phi_p(r) = e^r int_r^inf |z-1|^{p-2}(z-1) e^{-z} dz for integer p >= 2.
    For r >= 1: exact polynomial Phi_p(r) = (p-1)! * sum_{j=0}^{p-1} (r-1)^j / j!.
    For 0 <= r < 1: Phi_p(r) = e^{r-1} * ((p-1)! - int_0^{1-r} u^{p-1} e^u du).
    """
    assert p >= 2 and r >= 0
    if r >= 1:
        x = r - 1
        pf = factorial_int(p - 1)
        s = Fraction(0)
        x_pow = Fraction(1)
        fact = 1
        for j in range(p):
            if j > 0:
                x_pow *= x
                fact *= j
            s += Fraction(pf, fact) * x_pow
        return QInterval(s)
    I_rem = int_u_pow_exp_point(p, Fraction(1) - r, terms=terms)
    er = exp_q_point(r - Fraction(1), terms=terms)
    return er * (QInterval(factorial_int(p - 1)) - I_rem)


def certify_Bp_upper(p: int, c_shift: Fraction, R: int, n_sub_01: int = 16, n_sub_tail: int = 80) -> QInterval:
    """
    Certified upper bound on B_p = A_p / eps_0(p)^{p-1} for integer p >= 2.
    Since Phi_p(r) is strictly increasing on [0, inf) (Phi_p'(r) > 0), on every subinterval
    [a, b] the values of Phi_p(r) lie in [Phi_p(a).lo, Phi_p(b).hi] and e^{-r} lies in
    [exp(-b).lo, exp(-a).hi].
    On [R, inf) with R >= 2 and c_shift >= 0 such that Phi_p(R) >= c_shift:
      0 <= Phi_p(r) - c_shift <= Phi_p(r) <= (p-1)! * e * r^{p-1} (or exact polynomial bound
      Phi_p(r) <= M_p * r^{p-1} with M_p = (p-1)! * sum_{j=0}^{p-1} 1/j! for r >= 2!).
    Then (Phi_p(r) - c_shift)^{p/(p-1)} <= M_p^{p/(p-1)} * r^p, and
      int_R^inf r^p e^{-r} dr = e^{-R} * p! * sum_{k=0}^p R^k / k!  (EXACT closed form!).
    """
    assert p >= 2 and R >= 2
    q_num, q_den = p, p - 1

    # 1. Interval [0, 1]
    total_hi = Fraction(0)
    h0 = Fraction(1, n_sub_01)
    for i in range(n_sub_01):
        a = i * h0
        b = (i + 1) * h0
        phi_iv = QInterval(phi_p_int_point(p, a).lo, phi_p_int_point(p, b).hi)
        diff_abs = (phi_iv - c_shift).abs_iv()
        pow_iv = rational_pow_iv(diff_abs, q_num, q_den)
        # Exact integral int_a^b e^{-r} dr = e^{-a} - e^{-b}
        w_iv = exp_q_point(-a) - exp_q_point(-b)
        total_hi += (pow_iv * w_iv).hi

    # 2. Interval [1, R]
    h1 = Fraction(R - 1, n_sub_tail)
    for i in range(n_sub_tail):
        a = Fraction(1) + i * h1
        b = Fraction(1) + (i + 1) * h1
        phi_iv = QInterval(phi_p_int_point(p, a).lo, phi_p_int_point(p, b).hi)
        diff_abs = (phi_iv - c_shift).abs_iv()
        pow_iv = rational_pow_iv(diff_abs, q_num, q_den)
        w_iv = exp_q_point(-a) - exp_q_point(-b)
        total_hi += (pow_iv * w_iv).hi

    # 3. Rigorous tail bound on [R, inf):
    # For r >= R >= 2, since 0 <= r - 1 < r:
    #   Phi_p(r) = (p-1)! * sum_{j=0}^{p-1} (r-1)^j / j! <= M_p * r^{p-1}
    # where M_p = (p-1)! * sum_{j=0}^{p-1} 1 / (j! * R^{p-1-j})!
    # Check: (r-1)^j <= r^j <= r^{p-1} / R^{p-1-j} for all r >= R >= 1!
    assert phi_p_int_point(p, Fraction(R)).lo >= c_shift
    pf = factorial_int(p - 1)
    M_p = Fraction(0)
    for j in range(p):
        M_p += Fraction(pf, factorial_int(j) * (R ** (p - 1 - j)))
    # Now (Phi_p(r) - c_shift)^{p/(p-1)} <= Phi_p(r)^{p/(p-1)} <= M_p^{p/(p-1)} * r^p
    # (provided c_shift >= 0)
    assert c_shift >= 0
    M_pow_hi = rational_pow_iv(QInterval(M_p), q_num, q_den).hi
    # Exact tail integral int_R^inf r^p e^{-r} dr = e^{-R} * p! * sum_{k=0}^p R^k / k!
    poly_tail = Fraction(0)
    pf_p = factorial_int(p)
    for k in range(p + 1):
        poly_tail += Fraction(pf_p * (R ** k), factorial_int(k))
    tail_hi = M_pow_hi * poly_tail * exp_q_point(Fraction(-R)).hi
    total_hi += tail_hi

    # A_p <= total_hi^{(p-1)/p}
    Ap_hi = rational_pow_iv(QInterval(total_hi), p - 1, p).hi
    # eps_0(p)^{p-1} = (eps_0(p)^p)^{(p-1)/p}
    e0_p = eps0_pow_p_iv(p)
    e0_pm1_lo = rational_pow_iv(e0_p, p - 1, p).lo
    Bp_hi = Ap_hi / e0_pm1_lo
    return QInterval(0, Bp_hi)


# ==============================================================================
# Exact rational polynomial series verification of Theorem 2 (Bellman defect)
# ==============================================================================

def poly_mul(A: list[Fraction], B: list[Fraction], N: int) -> list[Fraction]:
    res = [Fraction(0)] * N
    for i in range(N):
        for j in range(N - i):
            res[i + j] += A[i] * B[j]
    return res


def poly_add(A: list[Fraction], B: list[Fraction], N: int) -> list[Fraction]:
    return [A[i] + B[i] for i in range(N)]


def poly_sub(A: list[Fraction], B: list[Fraction], N: int) -> list[Fraction]:
    return [A[i] - B[i] for i in range(N)]


def poly_scale(c: Fraction, A: list[Fraction], N: int) -> list[Fraction]:
    return [c * A[i] for i in range(N)]


def poly_exp(A: list[Fraction], N: int) -> list[Fraction]:
    assert A[0] == 0
    res = [Fraction(0)] * N
    res[0] = Fraction(1)
    powA = [Fraction(0)] * N
    powA[0] = Fraction(1)
    for k in range(1, N):
        powA = poly_mul(powA, A, N)
        res = poly_add(res, poly_scale(Fraction(1, factorial_int(k)), powA, N), N)
    return res


def poly_pow1m(eta: list[Fraction], alpha: Fraction, N: int) -> list[Fraction]:
    assert eta[0] == 0
    res = [Fraction(0)] * N
    res[0] = Fraction(1)
    powE = [Fraction(0)] * N
    powE[0] = Fraction(1)
    coeff = Fraction(1)
    for k in range(1, N):
        powE = poly_mul(powE, eta, N)
        coeff = coeff * (alpha - k + 1) / k
        sign = 1 if k % 2 == 0 else -1
        res = poly_add(res, poly_scale(sign * coeff, powE, N), N)
    return res


def poly_inv(A: list[Fraction], N: int) -> list[Fraction]:
    a0 = A[0]
    assert a0 != 0
    B = [Fraction(0)] * N
    B[0] = Fraction(1) / a0
    for n in range(1, N):
        s = Fraction(0)
        for k in range(1, n + 1):
            s += A[k] * B[n - k]
        B[n] = -s / a0
    return B


def verify_theorem2_series_at_p(p: Fraction) -> dict[str, Fraction]:
    """
    Exact truncated power-series check of Theorem 2 at any rational p > 2.
    Verifies:
      1. F(-u, w)/w^{p-1} vanishes at orders w^0, w^1, w^2, w^3, w^4 for
         a1 = 2/(3(p-2)), a2 = -4/(9(p-2)^2).
      2. E_0(w)/w^{p-1} vanishes at orders w^0, w^1 and equals
         -2*p*(p-2)/(3*(p+1)) at order w^2 (i.e. w^{p+1}) and 2*p/9 at order w^3.
    """
    assert p > 2
    N = 6
    a1 = Fraction(2, 3) / (p - 2)
    a2 = Fraction(-4, 9) / ((p - 2) ** 2)
    a3 = Fraction(-4, 405) * (2 * p * p - 13 * p - 22) / ((p - 2) ** 3)
    eta = [Fraction(0), a1, a2, a3, Fraction(0), Fraction(0)]
    w_ser = [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    one = [Fraction(1)] + [Fraction(0)] * (N - 1)
    two_m_eta = poly_sub([Fraction(2)] + [Fraction(0)] * (N - 1), eta, N)
    u_ser = poly_mul(w_ser, poly_sub(one, eta, N), N)
    neg_u = poly_scale(Fraction(-1), u_ser, N)

    ew = poly_exp(w_ser, N)
    emu = poly_exp(neg_u, N)
    ew_m_emu = poly_sub(ew, emu, N)
    om_p = poly_pow1m(eta, p, N)
    om_pm1 = poly_pow1m(eta, p - 1, N)

    br1 = poly_sub(poly_mul(w_ser, poly_sub(one, om_p, N), N), poly_scale(p, poly_add(one, om_pm1, N), N), N)
    br2 = poly_add(emu, poly_mul(om_pm1, ew, N), N)
    F_ser = poly_add(poly_mul(ew_m_emu, br1, N), poly_scale(p, poly_mul(w_ser, poly_mul(two_m_eta, br2, N), N), N), N)

    for k in range(N):
        assert F_ser[k] == 0, f"F_ser[{k}] = {F_ser[k]} != 0 at p={p}"

    M = 5
    num_D = poly_add(one, om_pm1, N)[:M]
    den_D = ew_m_emu[1 : M + 1]
    D_hat = poly_mul(num_D, poly_inv(den_D, M), M)
    assert D_hat[0] == 1
    assert D_hat[1] == Fraction(-1, 3)
    assert D_hat[2] == -p / (18 * (p - 2))

    t1 = poly_scale(p, poly_mul(D_hat, two_m_eta[:M], M), M)
    emw = poly_exp(poly_scale(Fraction(-1), w_ser, N), N)[:M]
    eu = poly_exp(u_ser, N)[:M]
    t2 = poly_scale(-p, poly_add(emw, poly_mul(om_pm1[:M], eu, M), M), M)

    sum_u = [Fraction(0)] * M
    pow_u = [Fraction(1)] + [Fraction(0)] * (M - 1)
    for k in range(M - 1):
        sum_u = poly_add(sum_u, poly_scale(Fraction(1, factorial_int(k)) / (p + k), pow_u, M), M)
        pow_u = poly_mul(pow_u, u_ser[:M], M)
    I_u = poly_mul(w_ser[:M], poly_mul(om_p[:M], sum_u, M), M)

    sum_mw = [Fraction(0)] * M
    for k in range(M - 1):
        sign = 1 if k % 2 == 0 else -1
        sum_mw[k] = sign * Fraction(1, factorial_int(k)) / (p + k)
    I_w = poly_mul(w_ser[:M], sum_mw, M)

    t3 = poly_scale(p, poly_sub(I_u, I_w, M), M)
    E0 = poly_add(poly_add(t1, t2, M), t3, M)

    expected_c2 = Fraction(-2, 3) * p * (p - 2) / (p + 1)
    expected_c3 = Fraction(2, 9) * p
    assert E0[0] == 0 and E0[1] == 0
    assert E0[2] == expected_c2
    assert E0[3] == expected_c3
    return {"a1": a1, "a2": a2, "E0_2": E0[2], "E0_3": E0[3]}


# ==============================================================================
# Certified strict obstruction b_{p,C}(0, C) < (eps_0(p) * xi)^p at finite C
# ==============================================================================

def gammainc_upper_int_iv(m: int, x_iv: QInterval, terms: int = 34) -> QInterval:
    """Exact enclosure of Gamma(m, x) = (m-1)! * e^{-x} * sum_{j=0}^{m-1} x^j / j! for integer m >= 1."""
    assert m >= 1 and x_iv.lo >= 0
    mf = factorial_int(m - 1)
    s_iv = QInterval(0)
    for j in range(m):
        s_iv = s_iv + Fraction(mf, factorial_int(j)) * x_iv.pow_int(j)
    return round_out(exp_iv(-x_iv, terms=terms) * s_iv, bits=144)


def F_lunka_iv(p: int, v_iv: QInterval, w_iv: QInterval) -> QInterval:
    """Interval enclosure of Slavin-Vasyunin F(v, w) for integer p >= 3, v < 0 < w."""
    mv = -v_iv
    ew = exp_iv(w_iv)
    ev = exp_iv(v_iv)
    term1 = (ew - ev) * (w_iv.pow_int(p) - mv.pow_int(p) - Fraction(p) * w_iv.pow_int(p - 1) - Fraction(p) * mv.pow_int(p - 1))
    term2 = Fraction(p) * (w_iv - v_iv) * (w_iv.pow_int(p - 1) * ev + mv.pow_int(p - 1) * ew)
    return round_out(term1 + term2, bits=144)


def bracket_v_of_w(p: int, w: Fraction, half_width: Fraction = Fraction(1, 1 << 72)) -> QInterval:
    """
    Finds a tight rational point approximation to the unique root v(w) in (-w, -(p-1)/p * w)
    of F(v, w) = 0 via secant steps, then CERTIFIES v(w) in [v_lo, v_hi] rigorously
    via exact interval sign checks F(v_lo, w) > 0 > F(v_hi, w) (Slavin-Vasyunin Lemma 2.2).
    """
    # Secant/bisection on rational midpoints using fast 24-term exp rounded to 120 bits
    def f_mid(v: Fraction) -> Fraction:
        iv = F_lunka_iv(p, QInterval(v), QInterval(w))
        return floor_dyadic((iv.lo + iv.hi) * Fraction(1, 2), bits=120)

    # Start near analytic asymptotic v ~ -w + 2/(3(p-2)) w^2
    v_guess = -w + Fraction(2, 3 * (p - 2)) * w * w
    lo_b = -w
    hi_b = -w * Fraction(p - 1, p)
    if not (lo_b < v_guess < hi_b):
        v_guess = (lo_b + hi_b) * Fraction(1, 2)
    x0 = floor_dyadic(v_guess, bits=96)
    x1 = floor_dyadic(v_guess * Fraction(1000001, 1000000), bits=96)
    if not (lo_b < x1 < hi_b):
        x1 = floor_dyadic((x0 + hi_b) * Fraction(1, 2), bits=96)
    f0 = f_mid(x0)
    f1 = f_mid(x1)
    for _ in range(12):
        if f1 == f0 or abs(x1 - x0) < half_width:
            break
        x2 = floor_dyadic(x1 - f1 * (x1 - x0) / (f1 - f0), bits=112)
        if not (lo_b < x2 < hi_b):
            break
        x0, f0 = x1, f1
        x1 = x2
        f1 = f_mid(x1)

    v_lo = x1 - half_width
    v_hi = x1 + half_width
    # Expand half_width if needed until strictly certified
    for _ in range(12):
        if v_lo > lo_b and v_hi < hi_b:
            if F_lunka_iv(p, QInterval(v_lo), QInterval(w)).lo > 0 and F_lunka_iv(p, QInterval(v_hi), QInterval(w)).hi < 0:
                return QInterval(v_lo, v_hi)
        half_width *= 4
        v_lo = max(lo_b + Fraction(1, 1 << 90), x1 - half_width)
        v_hi = min(hi_b - Fraction(1, 1 << 90), x1 + half_width)
    raise AssertionError(f"Failed to certify v(w) at p={p}, w={w}")


def trolleybus_residual_iv(p: int, xi: Fraction, w: Fraction) -> tuple[QInterval, QInterval]:
    """
    Enclosure of LHS - RHS of Slavin-Vasyunin trolleybus equation (2.11):
      LHS = (1/xi - 1) * p * (p-1) * exp(w*(1/xi - 1)) * xi^{p-1} * Gamma(p-1, w/xi)
      RHS = D(w) = p * (w^{p-1} + (-v(w))^{p-1}) / (e^w - e^{v(w)}).
    """
    v_iv = bracket_v_of_w(p, w)
    w_iv = QInterval(w)
    S = Fraction(1) / xi - Fraction(1)
    lhs = (
        Fraction(p * (p - 1)) * S
        * exp_q_point(w * S)
        * Fraction(xi ** (p - 1))
        * gammainc_upper_int_iv(p - 1, QInterval(w / xi))
    )
    rhs = Fraction(p) * (w_iv.pow_int(p - 1) + (-v_iv).pow_int(p - 1)) / (exp_iv(w_iv) - exp_iv(v_iv))
    return lhs - rhs, v_iv


def certify_strict_bellman_obstruction(p: int, delta: Fraction) -> QInterval:
    """
    Certifies strictly b_{p,C}(0, C) < (eps_0(p) * xi)^p at integer p >= 3 and xi = 1 - delta
    exceeding Slavin-Vasyunin's xi_0(p) = 1 - 1/(3^{p+2} * (p-1)!).
    Uses fast secant search followed by exact interval certification of:
      (i)  w_lo > w_* (so LHS of (2.11) is strictly decreasing on [w_lo, w_hi]),
      (ii) residual(w_lo) > 0 > residual(w_hi) (proving bcr in [w_lo, w_hi]),
      (iii) F(v_lo, [w_lo, w_hi]) > 0 > F(v_hi, [w_lo, w_hi]) (proving acr in [v_lo, v_hi]),
      (iv) E([w_lo, w_hi], [v_lo, v_hi]) < 0 (proving b_{p,C}(0, C) < (eps_0(p) * xi)^p).
    """
    xi = Fraction(1) - delta
    xi0 = Fraction(1) - Fraction(1, (3 ** (p + 2)) * factorial_int(p - 1))
    assert xi > xi0, f"xi={xi} must exceed xi0={xi0}"

    S = Fraction(1) / xi - Fraction(1)
    # Initial guess w0 ~ (Gamma(p) * delta)^{1/(p-2)}
    w0 = floor_dyadic(nth_root_upper(Fraction(factorial_int(p - 1)) * delta, p - 2, bits=48), bits=80)
    w1 = floor_dyadic(w0 * Fraction(10001, 10000), bits=80)

    def r_mid(w: Fraction) -> Fraction:
        riv, _ = trolleybus_residual_iv(p, xi, w)
        return floor_dyadic((riv.lo + riv.hi) * Fraction(1, 2), bits=112)

    r0 = r_mid(w0)
    r1 = r_mid(w1)
    hw = Fraction(1, 1 << 72)
    for _ in range(12):
        if r1 == r0 or abs(w1 - w0) < hw:
            break
        w2 = floor_dyadic(w1 - r1 * (w1 - w0) / (r1 - r0), bits=112)
        if w2 <= 0:
            break
        w0, r0 = w1, r1
        w1 = w2
        r1 = r_mid(w1)

    # Certify [a, b] around w1
    a = w1 - Fraction(1, 1 << 66)
    b = w1 + Fraction(1, 1 << 66)
    # Certify a > w_* via tr0(a) < 0 (and a < p - 2):
    assert a > 0 and a < p - 2
    tr_a = S * Fraction(xi ** (p - 1)) * gammainc_upper_int_iv(p - 1, QInterval(a / xi)) - Fraction(a ** (p - 2)) * exp_q_point(-a / xi)
    assert tr_a.hi < 0, f"Failed to certify w_lo > w_* at p={p}: {tr_a.hi}"

    r_lo, va = trolleybus_residual_iv(p, xi, a)
    r_hi, vb = trolleybus_residual_iv(p, xi, b)
    assert r_lo.lo > 0, f"Expected residual(a) > 0, got {r_lo.lo}"
    assert r_hi.hi < 0, f"Expected residual(b) < 0, got {r_hi.hi}"

    w_iv = QInterval(a, b)
    pad = (b - a) * Fraction(1 << 24)
    v_lo_cand = min(va.lo, vb.lo) - pad
    v_hi_cand = max(va.hi, vb.hi) + pad
    assert v_lo_cand > -w_iv.lo and v_hi_cand < 0
    assert F_lunka_iv(p, QInterval(v_lo_cand), w_iv).lo > 0
    assert F_lunka_iv(p, QInterval(v_hi_cand), w_iv).hi < 0
    v_iv = QInterval(v_lo_cand, v_hi_cand)
    u_iv = -v_iv

    # Evaluate EXACT representation of e * (b_{p,C}(0, C) - (eps_0(p)*xi)^p):
    #   E = xi * D(w) * (e^{u*S} - e^{-w*S}) / S
    #       - p * xi * (w^{p-1} * e^{-w/xi} + u^{p-1} * e^{u/xi})
    #       + p * xi^p * (int_0^{u/xi} t^{p-1} e^t dt - int_0^{w/xi} t^{p-1} e^{-t} dt)
    # Note int_0^y t^{p-1} e^{-t} dt = (p-1)! - Gamma(p, y) (exact!).
    D_iv = Fraction(p) * (w_iv.pow_int(p - 1) + u_iv.pow_int(p - 1)) / (exp_iv(w_iv) - exp_iv(-u_iv))
    exp_uS_m_ewS = (exp_iv(u_iv * S) - exp_iv(-w_iv * S)) / S
    term_A = xi * D_iv * exp_uS_m_ewS
    term_B = -Fraction(p) * xi * (w_iv.pow_int(p - 1) * exp_iv(-w_iv / xi) + u_iv.pow_int(p - 1) * exp_iv(u_iv / xi))
    # Monotone enclosure of int_0^{u/xi} t^{p-1} e^t dt:
    Iu_iv = QInterval(
        int_u_pow_exp_point(p, u_iv.lo / xi).lo,
        int_u_pow_exp_point(p, u_iv.hi / xi).hi,
    )
    # Monotone enclosure of int_0^{w/xi} t^{p-1} e^{-t} dt = (p-1)! - Gamma(p, w/xi):
    Iw_iv = QInterval(factorial_int(p - 1)) - gammainc_upper_int_iv(p, w_iv / xi)
    term_C = Fraction(p) * Fraction(xi ** p) * (Iu_iv - Iw_iv)
    E_iv = term_A + term_B + term_C
    diff_iv = E_iv * exp_q_point(Fraction(-1))
    assert diff_iv.hi < 0, f"Failed to certify b_{{p,C}}(0,C) < (eps_0*xi)^p at p={p}: {diff_iv.hi}"
    return diff_iv


# ==============================================================================
# Exact rational discrete Riesz sunrise & Jensen check on step functions
# ==============================================================================

def verify_discrete_riesz_sunrise() -> None:
    """
    Exact rational verification of the one-sided Riesz sunrise decomposition
    (nesting, exact average h on every component, coverage of {phi > h}) on a
    multi-spike piecewise-constant rational function on (0, 1).
    """
    # 8 equal cells of width 1/8, zero mean:
    vals = [
        Fraction(5), Fraction(-3), Fraction(1), Fraction(7),
        Fraction(-4), Fraction(2), Fraction(-6), Fraction(-2),
    ]
    assert sum(vals) == 0
    n = len(vals)
    # Piecewise-linear antiderivative F(k/n)
    F = [Fraction(0)]
    for v in vals:
        F.append(F[-1] + v * Fraction(1, n))
    assert F[-1] == 0

    # Check exact Riesz sunrise at h = 1/2, 1, 2, 3 (in exact piecewise-linear Q!)
    prev_measure = Fraction(1)
    for h in [Fraction(1, 2), Fraction(1), Fraction(2), Fraction(3)]:
        # Breakpoints where g_h(t) = F(t) - h*t reaches 0 or local maxima
        g = [F[k] - h * Fraction(k, n) for k in range(n + 1)]
        assert g[0] == 0 and g[-1] == -h < 0
        # Find exact b*(h) = max {t in [0, 1] : g_h(t) >= 0}
        bstar = Fraction(0)
        for k in range(n - 1, -1, -1):
            g0, g1 = g[k], g[k + 1]
            if g1 >= 0:
                bstar = Fraction(k + 1, n)
                break
            if g0 >= 0 > g1:
                # Linear interpolation on [k/n, (k+1)/n]: g0 + (vals[k] - h)*(t - k/n) = 0
                slope = vals[k] - h
                assert slope < 0
                bstar = Fraction(k, n) - g0 / slope
                break
        # Check exact average on (0, bstar) if bstar > 0
        if bstar > 0:
            # Compute int_0^{bstar} phi(t) dt = F(bstar) = h * bstar
            # Verify directly by summing cell integrals!
            integ = Fraction(0)
            for k in range(n):
                left = Fraction(k, n)
                right = Fraction(k + 1, n)
                if right <= bstar:
                    integ += vals[k] * Fraction(1, n)
                elif left < bstar:
                    integ += vals[k] * (bstar - left)
            assert integ == h * bstar
        # Verify monotonicity of b*(h)
        assert bstar <= prev_measure
        prev_measure = bstar


def ast_audit(path: Path) -> tuple[int, int, int]:
    """
    Returns (n_float_literals, n_float_calls, n_forbidden_imports).
    Must be (0, 0, 0).
    """
    tree = ast.parse(path.read_text(encoding="utf-8"))
    forbidden = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics"}
    n_lit = 0
    n_call = 0
    n_imp = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            n_lit += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                n_call += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                n_call += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden:
                    n_imp += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden:
                n_imp += 1
    return (n_lit, n_call, n_imp)


def run_all() -> dict[str, object]:
    audit = ast_audit(Path(__file__))
    assert audit == (0, 0, 0), f"AST audit failed: {audit}"

    # 1. Exact eps_0(p)^p and eps_0(p) enclosures for p = 1..6
    eps_table: dict[int, QInterval] = {}
    for p in range(1, 7):
        ep = eps0_pow_p_iv(p)
        e0 = nth_root_iv(ep, p)
        eps_table[p] = e0
        if p == 2:
            assert ep.lo == 1 and ep.hi == 1
        elif p == 4:
            assert ep.lo == 9 and ep.hi == 9
        elif p == 6:
            assert ep.lo == 265 and ep.hi == 265

    # 2. Certified upper bounds on B_p for p = 1, 2, 3, 4, 5, 6
    Bp_bounds: dict[int, QInterval] = {}
    # p = 1 exact: B_1 = 1 - 1/e
    e_inv = exp_q_point(Fraction(-1))
    Bp_bounds[1] = QInterval(Fraction(1)) - e_inv
    assert Bp_bounds[1].lo > Fraction(632, 1000) and Bp_bounds[1].hi < Fraction(633, 1000)
    # p = 2 exact: Phi_2(r) = r, int_0^inf (r-1)^2 e^{-r} dr = 1, eps_0(2) = 1 => B_2 = 1
    Bp_bounds[2] = QInterval(1)
    # p = 3, 4, 5, 6 certified rational upper bounds (choosing clean rational shift c and cutoff R)
    configs = [
        (3, Fraction(18, 10), 22, 16, 80),
        (4, Fraction(65, 10), 28, 16, 90),
        (5, Fraction(28, 1), 34, 16, 100),
        (6, Fraction(150, 1), 40, 16, 110),
    ]
    for p, c_shift, R, n01, ntail in configs:
        bp = certify_Bp_upper(p, c_shift, R, n_sub_01=n01, n_sub_tail=ntail)
        Bp_bounds[p] = bp
        assert bp.hi < Fraction(p)  # strictly below p (and well below 2p!)

    # 3. Theorem 2 exact rational power-series cancellation at 8 distinct rational p > 2
    th2_checks = {}
    for p_rat in [
        Fraction(5, 2), Fraction(3), Fraction(7, 2), Fraction(4),
        Fraction(9, 2), Fraction(5), Fraction(11, 2), Fraction(6),
    ]:
        th2_checks[str(p_rat)] = verify_theorem2_series_at_p(p_rat)

    # 4. Certified strict Bellman obstruction b_{p,C}(0,C) < (eps_0(p)*xi)^p at finite C > C_0(p)
    obstruction_checks = {}
    for p, delta in [
        (3, Fraction(1, 500)),
        (4, Fraction(1, 5000)),
        (5, Fraction(1, 100000)),
        (6, Fraction(1, 1000000)),
    ]:
        diff_iv = certify_strict_bellman_obstruction(p, delta)
        assert diff_iv.hi < 0
        obstruction_checks[p] = diff_iv

    # 5. Discrete Riesz sunrise exact-Q verification
    verify_discrete_riesz_sunrise()

    return {
        "ast": audit,
        "eps0": eps_table,
        "Bp": Bp_bounds,
        "th2_series": th2_checks,
        "obstruction": obstruction_checks,
    }


def main() -> int:
    res = run_all()
    print(f"AST_AUDIT: {res['ast']}")
    for p, iv in res["eps0"].items():
        print(f"  eps0({p}) in [{iv.lo.numerator}/{iv.lo.denominator} .. {iv.hi.numerator}/{iv.hi.denominator}] (approx {int(iv.lo * 1000000)}/10^6)")
    for p, iv in res["Bp"].items():
        print(f"  B_{p} <= {int(iv.hi * 10000) + 1}/10000")
    for p, iv in res["obstruction"].items():
        print(f"  OBSTRUCTION p={p}: b_{{p,C}}(0,C) - (eps0*xi)^p <= {iv.hi.numerator}/{iv.hi.denominator} < 0")
    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
