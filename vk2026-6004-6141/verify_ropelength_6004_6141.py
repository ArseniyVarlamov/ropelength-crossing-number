#!/usr/bin/env python3
"""Self-contained exact integer/rational certificate (50-digit outward intervals, stdlib only) for:
  Theorem 1.1 (Uniform, ALL knots & finite links, zero external small-C bounds):
      Rop(K) >= 6.004 * C(K)^(3/4)
  Theorem 1.2 (Single-term explicit asymptotic, ALL knots & finite links):
      Rop(K) >= 6.140 * C(K)^(3/4) - 0.526 * C(K)^(1/2)
  Theorem 1.3 (Explicit three-power bound, ALL knots & finite links):
      Rop(K) >= 6.1410 * C(K)^(3/4) - 0.05564 * C(K)^(1/2) - 2.9412 * C(K)^(1/4)
under the unit tube-radius convention.

Combines:
  1. Exact 3D Fourier flat-tube identity + Sherman-Morrison zonal transfer + multi-scale virials.
  2. Exact 1/8 second-derivative transfer lemma for L=1 and L=2 (removing 3rd/4th derivative errors).
  3. Extended Fary-Milnor / Fenchel Moving-Average Self-Tube Theorem on all 0 < u <= pi:
       - Certifies g''(q) > 0 for g(q) = S(sqrt(q)) on (0, 4) (with one-sided endpoint limit g'(4^-) = -1/(8*pi^2));
       - Certifies pointwise curvature-excess annihilation on (0, 2] via convex-secant Fubini bound;
       - Certifies exact monotone 2D lower bound on Psi_perp(d) over BOTH (0, 2] and (2, 3.14159] subset (2, pi),
         yielding > 1 full crossing of free self-tube deficit: C_FM(8) >= 1.0247, C_FM(38/5) >= 1.0305.
  4. Exact closed-form complex-Gaussian oscillatory moments for m00 and E_{ball,k^2} (local scale 10^220
     rounded outward to 10^50), eliminating oscillatory quadrature slack and tightening m00_L <= 1.639864.
  5. Package-S'-only uniform proof on all R >= 9/4 via y = 1/R in (0, 4/9] and centered enclosures.

Standard library only. Every proof decision uses outward-rounded integer interval arithmetic at
scale D = 10^50 (or local 10^220 for oscillatory moments, or exact Fractions/integers) with runtime
require(...) checks (python3 -O safe).
"""
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from pathlib import Path
from time import monotonic
import argparse
import json

D = 10**50  # outward fixed-point interval scale (50 decimal digits)


def require(cond, msg="verification failure"):
    if not cond:
        raise RuntimeError(msg)


def ceildiv(a, b):
    require(b > 0, "ceildiv denominator must be positive")
    return -((-a) // b)


class Iv:
    """Outward-rounded integer interval representing [lo/D, hi/D]."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        require(self.lo <= self.hi, f"empty interval: {self.lo} > {self.hi}")

    @staticmethod
    def rat(v):
        v = Q(v)
        n, d = v.numerator, v.denominator
        return Iv((n * D) // d, ceildiv(n * D, d))

    @staticmethod
    def hull(a, b):
        a, b = asiv(a), asiv(b)
        return Iv(min(a.lo, b.lo), max(a.hi, b.hi))

    def __add__(a, b):
        b = asiv(b)
        return Iv(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return Iv(-a.hi, -a.lo)

    def __sub__(a, b):
        b = asiv(b)
        return Iv(a.lo - b.hi, a.hi - b.lo)

    def __rsub__(a, b):
        b = asiv(b)
        return Iv(b.lo - a.hi, b.hi - a.lo)

    def __mul__(a, b):
        b = asiv(b)
        v1 = a.lo * b.lo
        v2 = a.lo * b.hi
        v3 = a.hi * b.lo
        v4 = a.hi * b.hi
        return Iv(min(v1, v2, v3, v4) // D, ceildiv(max(v1, v2, v3, v4), D))

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = asiv(b)
        require(b.lo > 0 or b.hi < 0, "interval division by zero")
        if b.hi < 0:
            return (-a) / (-b)
        vals = [(a.lo, b.lo), (a.lo, b.hi), (a.hi, b.lo), (a.hi, b.hi)]
        return Iv(min((x * D) // y for x, y in vals),
                  max(ceildiv(x * D, y) for x, y in vals))

    def __rtruediv__(a, b):
        return asiv(b) / a

    def sq(a):
        if a.lo >= 0:
            return Iv((a.lo * a.lo) // D, ceildiv(a.hi * a.hi, D))
        if a.hi <= 0:
            return Iv((a.hi * a.hi) // D, ceildiv(a.lo * a.lo, D))
        m = max(-a.lo, a.hi)
        return Iv(0, ceildiv(m * m, D))

    def __pow__(a, n):
        require(isinstance(n, int) and n >= 0, "integer power >= 0 required")
        if n == 0:
            return Iv(D)
        if n == 1:
            return a
        if n == 2:
            return a.sq()
        if n % 2 == 0 and a.lo < 0 < a.hi:
            return Iv(0, max(-a.lo, a.hi)) ** n
        ans = Iv(D)
        base = a
        k = n
        while k:
            if k & 1:
                ans = ans * base
            k >>= 1
            if k:
                base = base * base
        return ans

    def sqrt(a):
        require(a.lo >= 0, f"sqrt of negative interval: {a.lo}")
        lo = isqrt(a.lo * D)
        hi = isqrt(a.hi * D)
        if hi * hi < a.hi * D:
            hi += 1
        return Iv(lo, hi)

    def abs_iv(a):
        if a.lo >= 0:
            return a
        if a.hi <= 0:
            return -a
        return Iv(0, max(-a.lo, a.hi))

    def max_abs_upper(a):
        return max(abs(a.lo), abs(a.hi))

    def to_str(a, digits=8):
        s = 10**digits
        lo_d = (a.lo * s) // D
        hi_d = ceildiv(a.hi * s, D)
        def fmt(v):
            neg = v < 0
            v = abs(v)
            return f"{'-' if neg else ''}{v // s}.{v % s:0{digits}d}"
        return f"[{fmt(lo_d)}, {fmt(hi_d)}]"

    def lower_float(a):
        return a.lo / D

    def upper_float(a):
        return a.hi / D


def asiv(x):
    return x if isinstance(x, Iv) else Iv.rat(x)


# ============================================================================
# ELEMENTARY TRANSCENDENTAL FUNCTIONS (OUTWARD-ROUNDED EXACT INTERVALS)
# ============================================================================

def exp_neg_point(x_iv):
    """Enclose exp(-x) for narrow interval x_iv >= 0."""
    x = asiv(x_iv)
    require(x.lo >= 0, "exp_neg_point requires x >= 0")
    if x.hi == 0:
        return Iv(D)
    k = 0
    while x.hi > D // 8:
        x = x / 2
        k += 1
    total = Iv(D)
    term = Iv(D)
    N = 36  # even: last term +, next term -
    for n in range(1, N + 1):
        term = term * x / n
        total = total - term if (n & 1) else total + term
    rem = term * x / (N + 1)
    out = Iv(max(0, total.lo - rem.hi), total.hi)
    for _ in range(k):
        out = out.sq()
    return out


def exp_neg(x_iv):
    """Monotonicity-tight enclosure of exp(-x) on any interval x >= 0."""
    x = asiv(x_iv)
    require(x.lo >= 0, "exp_neg requires x >= 0")
    if x.lo == x.hi:
        return exp_neg_point(x)
    return Iv(exp_neg_point(Iv(x.hi)).lo, exp_neg_point(Iv(x.lo)).hi)


def atan_pos_point(x_iv, terms=48):
    """Enclose atan(x) for x >= 0 via half-angle reduction to x < 1/4."""
    x = asiv(x_iv)
    require(x.lo >= 0, "atan_pos requires x >= 0")
    if x.hi == 0:
        return Iv(0)
    scale = 1
    while x.hi >= D // 4:
        x = x / (1 + (1 + x.sq()).sqrt())
        scale *= 2
    xx = x * x
    power = x
    total = x
    for j in range(1, terms + 1):
        power = power * xx
        t = power / (2 * j + 1)
        total = total - t if (j & 1) else total + t
    rem = power * xx / (2 * terms + 3)
    if terms % 2 == 0:
        out = Iv(total.lo - rem.hi, total.hi)
    else:
        out = Iv(total.lo, total.hi + rem.hi)
    return scale * out


def compute_constants():
    pi = 16 * atan_pos_point(Iv.rat(Q(1, 5)), 65) - 4 * atan_pos_point(Iv.rat(Q(1, 239)), 28)
    u = Iv.rat(Q(1, 3))
    u2 = u * u
    p = u
    s = u
    N = 90
    for j in range(1, N + 1):
        p = p * u2
        s = s + p / (2 * j + 1)
    rem = p * u2 / (2 * N + 3) * Q(9, 8)
    ln2 = 2 * Iv(s.lo, s.hi + rem.hi)
    e_inv = exp_neg_point(Iv(D))
    return pi, ln2, e_inv


PI, LN2, E_INV = compute_constants()
require(PI.lo > Iv.rat(Q("3.1415926535897932384626433832795028841971")).hi, "pi lower sanity")
require(PI.hi < Iv.rat(Q("3.1415926535897932384626433832795028841972")).lo, "pi upper sanity")
SQRT_PI = PI.sqrt()
TWO_PI = 2 * PI
TWO_PI_SQ = 2 * PI * PI
# Straight-tube leading constant benchmark check: 16/(3*pi) in (1.697652, 1.697653)
_m00_base = Iv.rat(16) / (3 * PI)
require(_m00_base.lo > Iv.rat(Q("1.697652")).hi and _m00_base.hi < Iv.rat(Q("1.697653")).lo, "16/(3pi) sanity")


def log_pos_point(x_iv):
    x = asiv(x_iv)
    require(x.lo > 0, "log requires x > 0")
    k = 0
    while x.hi > (3 * D) // 2:
        x = x / 2
        k += 1
    while x.lo < (3 * D) // 4:
        x = x * 2
        k -= 1
    u = (x - 1) / (x + 1)
    u2 = u * u
    require(u.abs_iv().hi < D // 2, "log range reduction failed")
    p = u
    s = u
    N = 22
    for j in range(1, N + 1):
        p = p * u2
        s = s + p / (2 * j + 1)
    u_abs = u.abs_iv()
    rem_mag = (u_abs ** (2 * N + 3)) / (2 * N + 3) / (1 - u_abs.sq())
    res = 2 * Iv(s.lo - rem_mag.hi, s.hi + rem_mag.hi)
    if k != 0:
        res = res + k * LN2
    return res


def log_pos(x_iv):
    x = asiv(x_iv)
    require(x.lo > 0, "log_pos requires x > 0")
    if x.lo == x.hi:
        return log_pos_point(x)
    return Iv(log_pos_point(Iv(x.lo)).lo, log_pos_point(Iv(x.hi)).hi)


def asin_pos_point(x_iv):
    x = asiv(x_iv)
    require(0 <= x.lo and x.hi < D, "asin_pos requires 0 <= x < 1")
    if x.hi == 0:
        return Iv(0)
    arg = x / (1 + (1 - x.sq()).sqrt())
    return 2 * atan_pos_point(arg, 120)


def sin_cos_point(x_iv):
    """Enclose (sin(x), cos(x)) for point/narrow interval x >= 0 via exact range reduction mod pi/2."""
    x = asiv(x_iv)
    require(x.lo >= 0, "sin_cos_point requires x >= 0")
    half_pi = PI / 2
    # Reduce modulo pi/2 using integer quotient q = floor(x_mid / (pi/2))
    q = ((x.lo + x.hi) // 2) // half_pi.hi
    r = x - q * half_pi
    # Now |r| <= ~2.0; reduce further via r/2^m until |r| <= 1/4 using double-angle formulas?
    # Even simpler: |r| <= pi/2 + tiny < 1.6 => N=28 Taylor terms has 1.6^58 / 58! < 10^-66!
    r2 = r * r
    s_tot = r
    s_term = r
    c_tot = Iv(D)
    c_term = Iv(D)
    N = 28
    for n in range(1, N + 1):
        c_term = c_term * r2 / ((2 * n - 1) * (2 * n))
        s_term = s_term * r2 / ((2 * n) * (2 * n + 1))
        if n & 1:
            c_tot = c_tot - c_term
            s_tot = s_tot - s_term
        else:
            c_tot = c_tot + c_term
            s_tot = s_tot + s_term
    r_abs = r.abs_iv()
    r2_abs = r_abs.sq()
    c_rem = c_term.abs_iv() * r2_abs / ((2 * N + 1) * (2 * N + 2))
    s_rem = s_term.abs_iv() * r2_abs / ((2 * N + 2) * (2 * N + 3))
    sr = Iv(max(-D, s_tot.lo - s_rem.hi), min(D, s_tot.hi + s_rem.hi))
    cr = Iv(max(-D, c_tot.lo - c_rem.hi), min(D, c_tot.hi + c_rem.hi))
    m = q % 4
    if m == 0:
        return sr, cr
    if m == 1:
        return cr, -sr
    if m == 2:
        return -sr, -cr
    return -cr, sr


def sin_cos_iv(x_iv):
    """Enclosure of (sin(x), cos(x)) on any interval x >= 0 via midpoint + exact Lipschitz 1."""
    x = asiv(x_iv)
    if x.lo == x.hi:
        return sin_cos_point(x)
    mid = Iv((x.lo + x.hi) // 2)
    h = (x.hi - x.lo + 1) // 2
    sm, cm = sin_cos_point(mid)
    return (Iv(max(-D, sm.lo - h), min(D, sm.hi + h)),
            Iv(max(-D, cm.lo - h), min(D, cm.hi + h)))


def erf_pos_point(x_iv):
    """Exact enclosure of erf(x) for point/narrow x >= 0.
    For x <= 6: positive-term Kummer series erf(x) = (2x/sqrt(pi)) e^{-x^2} sum_{n>=0} (2x^2)^n / (2n+1)!!.
    For x > 6:  1 - e^{-x^2}/(sqrt(pi)*x) <= erf(x) <= 1.
    """
    x = asiv(x_iv)
    require(x.lo >= 0, "erf_pos requires x >= 0")
    if x.hi == 0:
        return Iv(0)
    if x.lo > 6 * D:
        e_hi = exp_neg_point(Iv(x.lo).sq()).hi
        tail_hi = (Iv(e_hi) / (SQRT_PI * Iv(x.lo))).hi
        return Iv(max(0, D - tail_hi), D)
    # Positive Kummer series (all terms > 0, zero cancellation!)
    x2 = x.sq()
    two_x2 = 2 * x2
    # Choose N so 2*x^2 / (2N+3) <= 1/2 (for x <= 6, 2x^2 <= 72 => N=140 gives tail < 10^-55)
    N = 150
    term = Iv(D)
    s = Iv(D)
    for n in range(1, N + 1):
        term = term * two_x2 / (2 * n + 1)
        s = s + term
    # Ratio of subsequent terms <= r = 2*x_hi^2 / (2*N + 3) < 1/2
    r_iv = two_x2 / (2 * N + 3)
    require(r_iv.hi < D, "erf Kummer tail ratio >= 1")
    tail = term * r_iv / (1 - r_iv)
    s = Iv(s.lo, s.hi + tail.hi)
    res = (2 * x / SQRT_PI) * exp_neg(x2) * s
    return Iv(max(0, res.lo), min(D, res.hi))


def erf_pos(x_iv):
    """Monotonicity-tight enclosure of erf(x) for any interval x >= 0."""
    x = asiv(x_iv)
    require(x.lo >= 0, "erf_pos requires x >= 0")
    if x.lo == x.hi:
        return erf_pos_point(x)
    return Iv(erf_pos_point(Iv(x.lo)).lo, erf_pos_point(Iv(x.hi)).hi)


# ============================================================================
# EXACT RATIONAL PARAMETERS (PACKAGE S AND PACKAGE L)
# ============================================================================

# Package S: valid for ALL R >= R_MIN_S = 21/10 = 2.10 (covers L >= 4*pi!)
R_MIN_S = Q(21, 10)
R_SPLIT = Q(16, 1)

PKG_S = {
    "name": "Package S' (Uniform & Small/Medium R >= 2.10, s2=1/5)",
    "R_min": R_MIN_S,
    "Ms": Q(8, 1),
    "a": Q(7, 10),
    "s2": Q(1, 5),
    "alpha_th": Q(3, 5),
    "c1_sub": Q(939, 1000),
    "c2_sub": Q(1895, 1000),
    "a1": [Q(1, 12), Q(1, 5), Q(2, 5), Q(4, 5), Q(3, 2), Q(3, 1), Q(6, 1)],
    "c1": [Q(2458, 10**6), Q(380, 10**6), Q(9285, 10**6), Q(-9714, 10**6),
           Q(3097, 10**6), Q(-411, 10**6), Q(107, 10**6)],
    "a2": [Q(1, 20), Q(1, 9)],
    "c2": [Q(344, 10**6), Q(769, 10**6)],
    "in_riesz_k2": True,
}

# Package L: valid for ALL R >= R_MIN_L = 9 (Explicit asymptotic & three-power bounds!)
R_MIN_L = Q(9, 1)
R_MID = Q(93655, 10000)  # 9.3655 (crossover between Package S' and Package L)

PKG_L = {
    "name": "Package L (Medium/Asymptotic R >= 9)",
    "R_min": R_MIN_L,
    "Ms": Q(38, 5),
    "a": Q(17, 20),
    "s2": Q(3, 50),
    "alpha_th": Q(1, 2),
    "c1_sub": Q(513, 1000),
    "c2_sub": Q(3764, 1000),
    "a1": [Q(1, 32), Q(1, 20), Q(1, 12), Q(1, 7), Q(1, 4), Q(2, 5), Q(2, 3), Q(1, 1),
           Q(3, 2), Q(5, 2), Q(4, 1), Q(6, 1), Q(9, 1), Q(14, 1), Q(22, 1), Q(35, 1),
           Q(55, 1), Q(90, 1)],
    "c1": [Q(1931, 10**6), Q(-3105, 10**6), Q(5149, 10**6), Q(-3346, 10**6),
           Q(9318, 10**6), Q(-17690, 10**6), Q(75424, 10**6), Q(-99820, 10**6),
           Q(30020, 10**6), Q(35229, 10**6), Q(-53979, 10**6), Q(45046, 10**6),
           Q(-24812, 10**6), Q(10623, 10**6), Q(-4306, 10**6), Q(1663, 10**6),
           Q(-566, 10**6), Q(122, 10**6)],
    "a2": [Q(1, 30), Q(1, 12), Q(1, 5)],
    "c2": [Q(353, 10**6), Q(191, 10**6), Q(1726, 10**6)],
    "in_riesz_k2": False,
}

# Target constants to certify:
C_UNIF_ALL    = Q(6004, 1000)     # 1501/250 = 6.004 (Theorem 1.1: ALL knots & finite links, Package S' alone)
C_ASY_LEAD_12 = Q(6140, 1000)     # 307/50   = 6.140 (Theorem 1.2: single-term explicit asymptotic)
C_ASY_CORR    = Q(526, 1000)      # 263/500  = 0.526 (Theorem 1.2: single-term C^(1/2) correction)
C_ASY_R16     = Q(37, 100)        # 37/100   = 0.370 (large-R >= 16 single-term correction)
C_ASY_LEAD_13 = Q(6141, 1000)     # 6141/1000 = 6.1410 (Theorem 1.3: explicit three-power bound)
C_ASY2_HALF   = Q(5564, 100000)   # 1391/25000 = 0.05564 (Theorem 1.3: C^(1/2) correction)
C_ASY2_QTR    = Q(29412, 10000)   # 7353/2500  = 2.9412  (Theorem 1.3: C^(1/4) correction)


# ============================================================================
# MODULE 1: 50-DIGIT CERTIFICATION OF 5-LINE FARY-MILNOR / FENCHEL SELF-TUBE THEOREM
# ============================================================================
def certify_fary_milnor_self_tube(Ms_list=(Q(8, 1), Q(38, 5))):
    """Certify in pure 50-digit outward-rounded integer interval arithmetic:
      (1) g''(q) > 0 for ALL q = 4*s^2 in (0, 4], where g(q) = S(sqrt(q));
      (2) Monotone 2D interval lower bound Psi_perp_lo(h_j) <= Psi_perp(h_j) on [0, 2];
      (3) Universal pointwise Fubini curvature-excess annihilation:
            (M_s/(3*pi^2))*(int rho_Gamma^2 - L/pi) + C_FM(M_s) <= Delta_self(Gamma)/(4*pi)
          for EVERY smooth unit-thickness knot or non-split link Gamma!
    """
    t0 = monotonic()
    # --- 1.1 Certify g''(q) > 0 on ALL of (0, 4] ---
    # Exact identity (since A_ss = B_ss = 0):
    #   16*pi^3*s^3 * g''(4*s^2) = 1/s + 1/2 - (1/2)*ln(s) + int_0^1 [Phi - (1+s)*Phi_s + s*(1-s)*Phi_ss] dt.
    s0 = Q(1, 12)
    ln2 = log_pos_point(Iv.rat(2))
    ln_inv_s0 = log_pos_point(Iv.rat(1 / s0))
    require(Q(1) / s0 > Q(1, 2) + s0, "FM Part A monotonicity")
    partA_lo = (Iv.rat(1 / s0) - Iv.rat(Q(1, 2) + s0) * ln_inv_s0 + Q(1, 2) - Iv.rat((1 + s0) * s0)
                + (ln2 - 1) - Iv.rat(1 + s0) * (ln2 - Q(1, 2)) - Iv.rat(3 + Q(3, 4) * s0))
    require(partA_lo.lo > 0, f"FM g''>0 Part A failed: {partA_lo.to_str(6)}")

    Ns_c, Nt_c = 24, 20
    s_grid_c = [s0 + (Q(1) - s0) * Q(i, Ns_c) for i in range(Ns_c + 1)]
    t_grid_c = [Q(j, Nt_c) for j in range(Nt_c + 1)]
    min_partB = None
    for i in range(Ns_c):
        s_iv = Iv(Iv.rat(s_grid_c[i]).lo, Iv.rat(s_grid_c[i + 1]).hi)
        H0_iv = 1 / s_iv + Q(1, 2) - Q(1, 2) * log_pos(s_iv)
        int_iv = Iv(0)
        for j in range(Nt_c):
            t_iv = Iv(Iv.rat(t_grid_c[j]).lo, Iv.rat(t_grid_c[j + 1]).hi)
            omt = 1 - t_iv
            opt = 1 + t_iv
            oms = 1 - s_iv
            ops = 1 + s_iv
            A_til = ops + oms * t_iv
            B = opt * (omt + s_iv * opt)
            sA_til = A_til.sqrt()
            s_omt = omt.sqrt()
            sA = s_omt * sA_til
            sB = B.sqrt()
            u = sA + sB
            us = Q(1, 2) * ((omt * s_omt) / sA_til + (opt * opt) / sB)
            uss = -Q(1, 4) * ((omt * omt * s_omt) / (A_til * sA_til) + (opt ** 4) / (B * sB))
            Phi = log_pos(u / 2)
            Phis = us / u
            Phiss = uss / u - Phis.sq()
            int_iv = int_iv + (Phi - ops * Phis + s_iv * oms * Phiss) * Iv.rat(Q(1, Nt_c))
        tot = H0_iv + int_iv
        require(tot.lo > 0, f"FM g''>0 Part B failed at bin {i}: {tot.to_str(6)}")
        min_partB = tot.lo if min_partB is None else min(min_partB, tot.lo)

    # --- 1.2 Exact 50-digit upper (midpoint) & lower (trapezoid) bounds on S(2s) via concavity of Phi(s, t) ---
    M_t = 24
    t_edges = [Q(1) - (Q(M_t - k, M_t) ** 3) for k in range(M_t + 1)]
    t_mids_w = [(Iv.rat((t_edges[k] + t_edges[k + 1]) / 2), Iv.rat(t_edges[k + 1] - t_edges[k])) for k in range(M_t)]
    t_nodes = [Iv.rat(te) for te in t_edges]
    t_widths = [Iv.rat(t_edges[k + 1] - t_edges[k]) for k in range(M_t)]

    def eval_Phi_pt(s_iv, t_iv):
        oms = 1 - s_iv
        ops = 1 + s_iv
        p1 = (1 - t_iv) * (ops + oms * t_iv)
        p2 = (1 + t_iv) * (ops - oms * t_iv)
        return log_pos((p1.sqrt() + p2.sqrt()) / 2)

    def S_upper_pt(s_iv):
        s = Iv(s_iv.lo)
        if s.lo >= D:
            return Iv(0)
        oms = 1 - s
        phi_int = Iv(0)
        for tm, wt in t_mids_w:
            phi_int = phi_int + eval_Phi_pt(s, tm) * wt
        val = (4 / (PI ** 3)) * oms * (Q(1, 2) - Q(1, 2) * log_pos_point(s) + phi_int)
        return Iv(val.hi)

    def S_lower_pt(s_iv):
        s = Iv(s_iv.hi)
        if s.hi >= D:
            return Iv(0)
        oms = 1 - s
        log_s = log_pos_point(s)
        vals = [Q(1, 2) * log_pos_point(1 + s)]
        for k in range(1, M_t):
            vals.append(eval_Phi_pt(s, t_nodes[k]))
        vals.append(Q(1, 2) * log_s)
        phi_lo = Iv(0)
        for k in range(M_t):
            phi_lo = phi_lo + Q(1, 2) * (vals[k] + vals[k + 1]) * t_widths[k]
        val = (4 / (PI ** 3)) * oms * (Q(1, 2) - Q(1, 2) * log_s + phi_lo)
        return Iv(max(0, val.lo))

    def neg_gp_upper_pt(s_iv):
        s = Iv(s_iv.lo)
        if s.lo >= D:
            return Iv(0)
        oms = 1 - s
        phi_int = Iv(0)
        for tm, wt in t_mids_w:
            phi_int = phi_int + eval_Phi_pt(s, tm) * wt
        F_up = Q(1, 2) - Q(1, 2) * log_pos_point(s) + phi_int
        val = (1 / (2 * (PI ** 3) * s)) * (F_up + oms / (2 * s))
        return Iv(val.hi)

    # Elementary straight-tube benchmark check: 2 * int_0^2 S(d) dd = 4 * int_0^1 S(2s) ds = 1/pi!
    # Since S(2s) is strictly decreasing and positive, Riemann lower sum <= 4*int_0^1 S(2s) ds <= 4*(s1*S(0+)...);
    # we check lower Riemann sum < 1/pi < upper sum (using analytic bound int_0^{s1} S(2s) ds <= (4/pi^3)*s1*(1 - 0.5*ln s1)).
    N_chk = 200
    sl_lo = Iv(0)
    sl_hi = Iv(0)
    ds_chk = Iv.rat(Q(1, N_chk))
    s1_chk = Iv.rat(Q(1, N_chk))
    # For s in (0, s1], Phi(s, t) <= Phi(s, 0) = (1/2)*ln(1+s) <= s/2, so
    # S(2s) <= (4/pi^3)*(1/2 - (1/2)*ln s + s/2), whose integral on [0, s1] is (4/pi^3)*s1*(1 - (1/2)*ln s1 + s1/4).
    sl_hi = sl_hi + (4 / (PI ** 3)) * s1_chk * (1 - Q(1, 2) * log_pos_point(s1_chk) + s1_chk / 4)
    for k in range(1, N_chk):
        s_k = Iv.rat(Q(k, N_chk))
        sl_lo = sl_lo + S_lower_pt(s_k) * ds_chk
        sl_hi = sl_hi + S_upper_pt(s_k) * ds_chk
    inv_pi = 1 / PI
    require((4 * sl_lo).lo < inv_pi.hi and (4 * sl_hi).hi > inv_pi.lo,
            f"straight-line Abel identity 2*int_0^2 S = 1/pi failed: [{(4*sl_lo).lower_float():.6f}, {(4*sl_hi).upper_float():.6f}] vs {inv_pi.lower_float():.6f}")

    # --- 1.3 Monotone 2D interval lower bound on Psi_perp(h_j) for h in (0, 2] (Nh=160, Nrho=320, Nmu=220) ---
    Nh = 160
    h_grid = [Q(2 * j, Nh) for j in range(Nh + 1)]

    N_stab = 1000
    S_lo_tab = [None] + [S_lower_pt(Iv.rat(Q(k, N_stab))) for k in range(1, N_stab + 1)]
    S_lo_tab[0] = S_lo_tab[1]
    for k in range(N_stab - 1, -1, -1):
        if S_lo_tab[k].lo < S_lo_tab[k + 1].lo:
            S_lo_tab[k] = S_lo_tab[k + 1]
    S_tab_lo = [s.lo for s in S_lo_tab]

    def F_mu_iv(m_q):
        if m_q <= Q(-1):
            return -PI
        if m_q >= Q(1):
            return PI
        if m_q == 0:
            return Iv(0)
        if m_q < 0:
            mp = Iv.rat(-m_q)
            return -(2 * (mp * (1 - mp.sq()).sqrt() + asin_pos_point(mp)))
        mp = Iv.rat(m_q)
        return 2 * (mp * (1 - mp.sq()).sqrt() + asin_pos_point(mp))

    Nmu = 220
    mu_edges = [Q(-1) + Q(2 * k, Nmu) for k in range(Nmu + 1)]
    F_mu = [F_mu_iv(m_q) for m_q in mu_edges]
    mu_w_lo = [(F_mu[k + 1] - F_mu[k]).lo for k in range(Nmu)]
    for w_i in mu_w_lo:
        require(w_i > 0, "FM mu weight nonpositive")
    mu_lo_ints = [Iv.rat(mu_edges[k]).lo for k in range(Nmu)]

    Nrho = 320
    Psi_lo = [None] * (Nh + 1)
    for j in range(1, Nh + 1):
        d_q = h_grid[j]
        d_iv = Iv.rat(d_q)
        d2_hi = d_iv.sq().hi
        rmax_q = Q(2) + d_q
        dr_lo = Iv.rat(rmax_q / Nrho).lo
        acc_lo = 0
        for ir in range(Nrho):
            ra_q = rmax_q * Q(ir, Nrho)
            rb_q = rmax_q * Q(ir + 1, Nrho)
            ra = Iv.rat(ra_q)
            rb = Iv.rat(rb_q)
            ra2_hi = ra.sq().hi
            rb2_hi = rb.sq().hi
            td_ra_lo = (2 * d_iv * ra).lo
            td_ra_hi = (2 * d_iv * ra).hi
            td_rb_lo = (2 * d_iv * rb).lo
            td_rb_hi = (2 * d_iv * rb).hi
            if rb_q > Q(2) - d_q:
                m_cut = (rb_q * rb_q + d_q * d_q - Q(4)) / (Q(2) * d_q * rb_q)
                if m_cut >= Q(1):
                    continue
                im_start = max(0, int((m_cut + Q(1)) * Nmu // Q(2)))
            else:
                im_start = 0
            for im in range(im_start, Nmu):
                mla = mu_lo_ints[im]
                if mla >= 0:
                    term_a = -(td_ra_lo * mla // D)
                    term_b = -(td_rb_lo * mla // D)
                else:
                    term_a = ceildiv(-td_ra_hi * mla, D)
                    term_b = ceildiv(-td_rb_hi * mla, D)
                w2_hi = max(ra2_hi + d2_hi + term_a, rb2_hi + d2_hi + term_b)
                if w2_hi >= 4 * D:
                    continue
                if w2_hi <= 0:
                    idx = 0
                else:
                    rhs = w2_hi * N_stab * N_stab
                    idx = isqrt((rhs + 4 * D - 1) // (4 * D))
                    if 4 * D * idx * idx < rhs:
                        idx += 1
                    if idx >= N_stab:
                        continue
                s_lo = S_tab_lo[idx]
                if s_lo > 0:
                    acc_lo += (mu_w_lo[im] * s_lo) // D
        Psi_lo[j] = Iv((dr_lo * acc_lo) // D)

    # --- 1.3b Extended moving-average self-tube deficit on h in (2, pi) ---
    # Moving-average theorem extends to all 0 < u <= pi, so every pair with 2 < h < pi in Gamma^2 \ P
    # yields pure free crossing deficit delta_* = 2 * int_2^pi Psi_perp(h) sin(h) dh (zero curvature excess!).
    # On d > 2, rho in [d-2, d+2] and mu > sqrt(1 - 4/d^2) > 0, so a dedicated mu-grid on [0, 1] is exact.
    Nh_ext = 80
    h_max_q = Q(314159, 100000)
    require(Iv.rat(h_max_q).hi < PI.lo, "FM h_max_q must be strictly below pi")
    h_ext_grid = [Q(2) + (h_max_q - Q(2)) * Q(j, Nh_ext) for j in range(Nh_ext + 1)]
    cos_ext = [sin_cos_point(Iv.rat(hq))[1] for hq in h_ext_grid]

    Nmu_ext = 240
    mu_edges_ext = [Q(k, Nmu_ext) for k in range(Nmu_ext + 1)]
    F_mu_ext = [F_mu_iv(m_q) for m_q in mu_edges_ext]
    mu_w_lo_ext = [(F_mu_ext[k + 1] - F_mu_ext[k]).lo for k in range(Nmu_ext)]
    for w_i in mu_w_lo_ext:
        require(w_i > 0, "FM ext mu weight nonpositive")
    mu_lo_ints_ext = [Iv.rat(mu_edges_ext[k]).lo for k in range(Nmu_ext)]

    Nrho_ext = 200
    delta_ext_lo = Iv(0)
    for j in range(1, Nh_ext + 1):
        d_q = h_ext_grid[j]
        d_iv = Iv.rat(d_q)
        d2_hi = d_iv.sq().hi
        rmin_q = d_q - Q(2)
        dr_lo = Iv.rat(Q(4, Nrho_ext)).lo
        acc_lo = 0
        for ir in range(Nrho_ext):
            ra_q = rmin_q + Q(4 * ir, Nrho_ext)
            rb_q = rmin_q + Q(4 * (ir + 1), Nrho_ext)
            ra = Iv.rat(ra_q)
            rb = Iv.rat(rb_q)
            ra2_hi = ra.sq().hi
            rb2_hi = rb.sq().hi
            td_ra_lo = (2 * d_iv * ra).lo
            td_rb_lo = (2 * d_iv * rb).lo
            m_cut_b = (rb_q * rb_q + d_q * d_q - Q(4)) / (Q(2) * d_q * rb_q)
            m_cut_a = (ra_q * ra_q + d_q * d_q - Q(4)) / (Q(2) * d_q * ra_q) if ra_q > 0 else Q(1)
            m_cut = max(m_cut_a, m_cut_b)
            if m_cut >= Q(1):
                continue
            im_start = max(0, int(m_cut * Nmu_ext))
            for im in range(im_start, Nmu_ext):
                mla = mu_lo_ints_ext[im]  # >= 0
                term_a = -(td_ra_lo * mla // D)
                term_b = -(td_rb_lo * mla // D)
                w2_hi = max(ra2_hi + d2_hi + term_a, rb2_hi + d2_hi + term_b)
                if w2_hi >= 4 * D:
                    continue
                if w2_hi <= 0:
                    idx = 0
                else:
                    rhs = w2_hi * N_stab * N_stab
                    idx = isqrt((rhs + 4 * D - 1) // (4 * D))
                    if 4 * D * idx * idx < rhs:
                        idx += 1
                    if idx >= N_stab:
                        continue
                s_lo = S_tab_lo[idx]
                if s_lo > 0:
                    acc_lo += (mu_w_lo_ext[im] * s_lo) // D
        psi_j = Iv((dr_lo * acc_lo) // D)
        sin_int_ext = cos_ext[j - 1] - cos_ext[j]
        require(sin_int_ext.lo > 0, "FM ext sin integral nonpositive")
        delta_ext_lo = delta_ext_lo + 2 * psi_j * sin_int_ext
    require(delta_ext_lo.lo > Iv.rat(Q(6, 100)).hi, "FM extended [2,pi] deficit unexpectedly small")

    # --- 1.4 Certify universal Fubini curvature-excess annihilation & C_FM(M_s) ---
    u0 = h_grid[1]  # = 1/80
    s_u0 = Iv.rat(u0 / 2)
    c_small_chk = Iv.rat(Q(1000, 998)) + Iv.rat(Q(2000, 999)) * Q(1, 4) * s_u0 * log_pos_point(1 / s_u0) + s_u0.sq()
    require(c_small_chk.hi < Iv.rat(Q(3, 2)).lo, "FM small-u K_sec bound failed")

    Nu1, Nu2 = 360, 120
    u_edges = [u0 + (Q(2) - u0) * Q(k, Nu1) for k in range(Nu1 + 1)]
    pi_hi_q = Q(31416, 10000)
    require(Iv.rat(pi_hi_q).lo > PI.hi, "pi_hi_q must exceed pi")
    for k in range(1, Nu2 + 1):
        u_edges.append(Q(2) + (pi_hi_q - Q(2)) * Q(k, Nu2))
    Nu = len(u_edges) - 1

    K_sec_hi = []
    for k in range(Nu):
        ua = Iv.rat(u_edges[k])
        s_ua, _ = sin_cos_point(ua / 2)
        b_mvt = neg_gp_upper_pt(s_ua)
        S_top = S_upper_pt(s_ua)
        S_bot = S_lower_pt(ua / 2) if u_edges[k] < 2 else Iv(0)
        den = ua.sq() - 4 * s_ua.sq()
        require(den.lo > 0, "FM K_sec denom nonpositive")
        b_sec = Iv(max(0, (S_top - S_bot).hi)) / Iv(den.lo)
        K_sec_hi.append(Iv(min(b_mvt.hi, b_sec.hi)))

    def int_u_minus_a_K(a_q):
        acc = Iv(0)
        for k in range(Nu):
            if u_edges[k + 1] <= a_q:
                continue
            ua_eff = max(u_edges[k], a_q)
            ub = u_edges[k + 1]
            acc = acc + Iv.rat(Q(1, 2) * ((ub - a_q) ** 2 - (ua_eff - a_q) ** 2)) * K_sec_hi[k]
        return Iv(acc.hi)

    cos_h = [Iv(D)] + [sin_cos_point(Iv.rat(h_grid[j]))[1] for j in range(1, Nh + 1)]
    tan_h_2 = [Iv(0)]
    for j in range(1, Nh + 1):
        sj, cj = sin_cos_point(Iv.rat(h_grid[j] / 2))
        tan_h_2.append(2 * sj / cj)
    require(tan_h_2[1].hi < (Iv.rat(Q(101, 100)) * Iv.rat(u0)).lo, "FM 2tan(h1/2) bound")

    big_u_int = Iv(0)
    for k in range(Nu):
        big_u_int = big_u_int + Iv.rat(Q(1, 2) * (u_edges[k + 1] ** 2 - u_edges[k] ** 2)) * K_sec_hi[k]

    fm_raw_lo = Iv(0)
    for j in range(1, Nh + 1):
        fm_raw_lo = fm_raw_lo + 2 * Psi_lo[j] * (cos_h[j - 1] - cos_h[j])

    c_fm_map = {}
    max_frac_map = {}
    for Ms in Ms_list:
        fm_free_lo = Iv(0)
        max_rat = 0.0
        for j in range(1, Nh + 1):
            ha = h_grid[j - 1]
            hb = h_grid[j]
            if j == 1:
                wtot_hi = (Iv.rat(3) / (2 * (PI ** 3))) * Iv.rat(Q(101, 100) * u0 * Q(10, 27)) + big_u_int * tan_h_2[1]
            else:
                w_dir = int_u_minus_a_K(ha)
                w_red = 8 * int_u_minus_a_K(max(Q(2), 2 * ha)) if (2 * hb > 2 and 2 * ha < pi_hi_q) else Iv(0)
                wtot_hi = (w_dir + w_red) * tan_h_2[j]
            exc_hi = (2 * Iv.rat(Ms) / (3 * PI * PI)) * wtot_hi
            dself_lo = Psi_lo[j] / (2 * PI)
            require(dself_lo.lo > exc_hi.hi,
                    f"FM annihilation failed at bin {j} (Ms={Ms}): dself={dself_lo.to_str(5)} <= exc={exc_hi.to_str(5)}")
            max_rat = max(max_rat, exc_hi.upper_float() / dself_lo.lower_float())
            sin_int = cos_h[j - 1] - cos_h[j]
            require(sin_int.lo > 0, "FM sin integral nonpositive")
            fm_free_lo = fm_free_lo + 4 * PI * (dself_lo - exc_hi) * sin_int
        c_fm_map[Ms] = Iv((fm_free_lo + delta_ext_lo).lo)
        max_frac_map[Ms] = max_rat

    print(f"[Module 1] Fary-Milnor/Fenchel Self-Tube PASS ({monotonic()-t0:.2f}s): "
          f"g''>0 (PartA>={partA_lo.lower_float():.3f}, PartB>={Iv(min_partB).lower_float():.3f}), "
          f"FM_raw(0,2]>={fm_raw_lo.lower_float():.5f}, delta_(2,pi)>={delta_ext_lo.lower_float():.6f}, "
          f"C_FM(8.0)>={c_fm_map[Q(8,1)].lower_float():.6f} (frac<={max_frac_map[Q(8,1)]:.4f}), "
          f"C_FM(7.6)>={c_fm_map[Q(38,5)].lower_float():.6f} (frac<={max_frac_map[Q(38,5)]:.4f})", flush=True)
    return {
        "c_fm": c_fm_map,
        "max_frac": max_frac_map,
        "fm_raw_lower": fm_raw_lo.lower_float(),
        "delta_ext_2_to_pi_lower": delta_ext_lo.lower_float(),
        "straight_line_check_bounds": [round((4 * sl_lo).lower_float(), 7), round((4 * sl_hi).upper_float(), 7)],
        "gpp_partA_lower": partA_lo.lower_float(),
        "gpp_partB_lower": Iv(min_partB).lower_float(),
    }


# ============================================================================
# MODULE 2: EXACT FOURIER FLAT-TUBE SHERMAN-MORRISON INEQUALITY FOR ALL k > 0
# ============================================================================
def build_W_series_exact(N_max=22):
    """Exact rational coefficients W_{L,n} in w_L(k) = sum_{n>=L} W_{L,n} (k/2)^(2n)."""
    leg_proj = [[Q(0)] * (N_max + 1) for _ in range(N_max + 1)]
    for m in range(N_max + 1):
        for L in range(m + 1):
            leg_proj[m][L] = Q((2 * L + 1) * factorial(m) ** 2, factorial(m - L) * factorial(m + L + 1))
    W_tab = [[Q(0)] * (N_max + 1) for _ in range(N_max + 1)]
    for n in range(N_max + 1):
        pref = Q((-1) ** n, factorial(n) * factorial(n + 1))
        c_u = [Q(0)] * (n + 1)
        for j in range(n + 1):
            c_u[j] += Q(((-1) ** j) * comb(n, j))
        for j in range(n):
            c_u[j + 1] += Q(2 * n * ((-1) ** j) * comb(n - 1, j), 2 * j + 1)
        for L in range(n + 1):
            W_tab[L][n] = pref * sum(c_u[m] * leg_proj[m][L] for m in range(L, n + 1))
    # Sanity checks on leading exact coefficients:
    require(W_tab[0][0] == Q(1), "W[0][0]")
    require(W_tab[0][1] == Q(-3, 4), "W[0][1]")
    require(W_tab[1][1] == Q(-1, 4), "W[1][1]")
    return W_tab


def certify_sherman_morrison(pkg):
    """Certify the exact Fourier Flat-Tube Sherman-Morrison transfer inequality for ALL k > 0:
      - On (0, k0], k0 = 2*pi^2/Ms:
          D_eff(k) := w0(k)^2 - (1 - k*Ms/(2*pi^2)) * S_perp(k) > 0, and
          [(2*pi^2 - k*h_hat(k)) * D_eff(k) - (2*pi^2 - k*Ms) * alpha(k)^2] / k > 0.
      - On [k0, inf):
          k * (h1_hat(k) + h2_hat(k)) < 2*pi^2.
    """
    t0 = monotonic()
    Ms = pkg["Ms"]
    a = pkg["a"]
    s2 = pkg["s2"]
    al_th = pkg["alpha_th"]
    c1 = pkg["c1_sub"]
    c2 = pkg["c2_sub"]

    N_W = 22
    W_tab = build_W_series_exact(N_W)
    W_iv = [[Iv.rat(W_tab[L][n]) for n in range(N_W + 1)] for L in range(N_W + 1)]
    # Exact alpha(k) = 2*J1(k)/k = sum_{n>=0} A_n (k/2)^(2n), A_n = (-1)^n / (n!(n+1)!)
    A_tab = [Q((-1) ** n, factorial(n) * factorial(n + 1)) for n in range(N_W + 1)]
    A_iv = [Iv.rat(v) for v in A_tab]
    # Difference coefficients for (w0(k) - alpha(k)) / k^2 = sum_{n>=1} (W_{0,n} - A_n)/4 * (k/2)^(2n-2)
    G1_iv = [Iv.rat((W_tab[0][n] - A_tab[n]) / 4) for n in range(1, N_W + 1)]
    # Exact ratio lam0 / lam_L = (2L - 1)(2L + 3) / 3 for L >= 1:
    lam_ratio = [None] + [Iv.rat(Q((2 * L - 1) * (2 * L + 3), 3)) for L in range(1, N_W + 1)]

    # Upper bound on k0 = 2*pi^2/Ms (certainly < 3 for Ms >= 7.6):
    k0_iv = TWO_PI_SQ / Iv.rat(Ms)
    require(k0_iv.hi < 3 * D, "k0 must be < 3")
    # Rigorous truncation bounds valid for ALL k in [0, 3] (so t = (k/2)^2 <= 9/4):
    # |W_{L,n}| <= 4*n^2 / (n!(n+1)!), ratio of n+1 to n term at t=9/4 is <= 2*(9/4)/(23*24) < 1/100 => sum <= 2 * first term!
    t_max = Q(9, 4)
    n1 = N_W + 1
    first_W_tail = Q(4 * n1 * n1, factorial(n1) * factorial(n1 + 1)) * (t_max ** n1)
    # Check ratio < 1/2:
    ratio_W = Q((n1 + 1) ** 2, n1 * n1 * (n1 + 1) * (n1 + 2)) * t_max
    require(ratio_W < Q(1, 2), "W tail ratio")
    W_tail_err = Iv.rat(2 * first_W_tail)  # uniform bound on |w_L(k) - sum_{n<=N_W}| for ALL L <= N_W, k in [0, 3]!
    A_tail_err = Iv.rat(2 * Q(1, factorial(n1) * factorial(n1 + 1)) * (t_max ** n1))
    # Tail of (w0 - alpha)/k^2: factor 1/4 * (W_tail + A_tail) / t? Better: bound sum_{n>=n1} (4n^2+1)/(n!(n+1)!) * (1/4) * t_max^(n-1)
    G1_tail_err = Iv.rat(2 * Q(4 * n1 * n1 + 1, 4 * factorial(n1) * factorial(n1 + 1)) * (t_max ** (n1 - 1)))
    # Tail of sum_{L >= n1} (lam0/lam_L) * w_L(k)^2 / k^2:
    # For L >= n1, w_L(k)/k = (k/4) * sum_{n>=L} W_{L,n} * t^(n-1), so
    # (w_L(k)/k)^2 <= (t_max/4) * (2 * (4*L^2 / (L!(L+1)!)) * t_max^(L-1))^2 = t_max * (4*L^2 / (L!(L+1)!) * t_max^(L-1))^2.
    # Using lam0/lam_L = (2L-1)(2L+3)/3 <= 2*L^2 and geometric ratio <= 1/2 across L >= n1:
    S_Ltail_div_k2 = Iv.rat(2 * Q(2 * n1 * n1) * t_max * ((Q(4 * n1 * n1, factorial(n1) * factorial(n1 + 1)) * (t_max ** (n1 - 1))) ** 2))

    # Helper: h1_hat(k) = 8*pi*a*c1 * sum_{n>=0} (-1)^n (ak)^(2n) / ((2n+1)!(2n+1)(2n+3))
    # For ak <= 8 (k <= 8/a): N_h1 = 36 terms gives 8^74 / (75! * 75 * 77) < 10^-48!
    N_h1 = 40
    H1_pref = 8 * PI * Iv.rat(a * c1)

    def h1_hat_series(k_iv):
        """Forward recurrence for h1_hat(k) = 8*pi*a*c1 * sum_{n>=0} (-1)^n (ak)^(2n) / ((2n+1)!(2n+1)(2n+3))."""
        ak = Iv.rat(a) * k_iv
        require(ak.hi <= 9 * D, "ak > 9 in series")
        z = ak.sq()
        # t_n = (-1)^n z^n / (2n+1)!; summand = t_n / ((2n+1)(2n+3))
        t_n = Iv(D)
        val = Iv.rat(Q(1, 3))
        for n in range(1, N_h1 + 1):
            t_n = (-t_n) * z / (2 * n * (2 * n + 1))
            val = val + t_n / ((2 * n + 1) * (2 * n + 3))
        # Next term magnitude upper bound (alternating series since (2N+3)*(2N+4) > 81 >= z):
        t_next = t_n.abs_iv() * Iv(z.hi) / ((2 * N_h1 + 2) * (2 * N_h1 + 3))
        rem_mag = t_next / ((2 * N_h1 + 3) * (2 * N_h1 + 5))
        return H1_pref * Iv(val.lo - rem_mag.hi, val.hi + rem_mag.hi)

    def h2_hat_iv(k_iv):
        return Iv.rat(c2) * exp_neg(k_iv.sq() / Iv.rat(4 * s2))

    # --- PART A: Certify on (0, k0_hi] using singularity-free F(k) ---
    # First check k = 0 limit: Ms - h_hat(0) > 0
    h0_iv = H1_pref * Q(1, 3) + Iv.rat(c2)
    require(Iv.rat(Ms).lo > h0_iv.hi, "h_hat(0) >= Ms")

    def eval_F_and_Deff(k_iv):
        """Evaluate D_eff(k) and F(k) = [(2*pi^2 - k*h_hat)*D_eff - (2*pi^2 - k*Ms)*alpha^2]/k
        on interval k_iv subset [0, k0_hi], with ZERO 1/k singularity!
        """
        t = (k_iv / 2).sq()  # (k/2)^2
        # w0(k) and alpha(k) via Horner in t:
        w0 = W_iv[0][N_W]
        al = A_iv[N_W]
        for n in range(N_W - 1, -1, -1):
            w0 = w0 * t + W_iv[0][n]
            al = al * t + A_iv[n]
        w0 = Iv(w0.lo - W_tail_err.hi, w0.hi + W_tail_err.hi)
        al = Iv(al.lo - A_tail_err.hi, al.hi + A_tail_err.hi)

        # g1(k) = (w0(k) - alpha(k)) / k^2:
        g1 = G1_iv[-1]
        for idx in range(len(G1_iv) - 2, -1, -1):
            g1 = g1 * t + G1_iv[idx]
        g1 = Iv(g1.lo - G1_tail_err.hi, g1.hi + G1_tail_err.hi)

        # w_L_tilde(k) = w_L(k) / (k/2)^(2L) for L = 1..N_W:
        # Specifically we need S_perp(k) / k^2!
        # Since w_L(k) = (k/2)^2 * sum_{n>=L} W_{L,n} t^(n-1) for L >= 1:
        # w_L(k) / k = (k/4) * sum_{n>=L} W_{L,n} t^(n-1) => (w_L(k)/k)^2 = (t/4) * (sum_{n>=L} W_{L,n} t^(n-1))^2!
        # Wait: even simpler! For L=1, w1(k)/k^2 = (1/4) * sum_{n>=1} W_{1,n} t^(n-1),
        # so w1(k)^2 / (theta(k) * k^2) = ((1 + al_th*k^2)/al_th) * (w1(k)/k^2)^2!!
        # Check! theta(k) = al_th*k^2 / (1 + al_th*k^2) => 1/(theta(k)*k^2) = (1 + al_th*k^2)/(al_th * k^4)!
        # So w1^2 / (theta * k^2) = ((1 + al_th*k^2)/al_th) * (w1/k^2)^2 (O(1) at k=0!).
        # And w2^2 / (theta * k^2) = ((1 + al_th*k^2)/al_th) * (w2/k^2)^2 = O(k^4) at k=0!
        # And for L >= 3: w_L^2 / k^2 = (1/4) * t^(2L-1) * (sum_{n>=L} W_{L,n} t^(n-L))^2!
        k2 = k_iv.sq()
        inv_th_k2 = (1 + Iv.rat(al_th) * k2) / Iv.rat(al_th)  # 1/(theta(k)*k^2) * k^2 = (1+al*k^2)/al

        def wL_div_k2(L):
            # sum_{n=L}^{N_W} W_{L,n} t^(n-1) / 4
            s_val = W_iv[L][N_W]
            for n in range(N_W - 1, L - 1, -1):
                s_val = s_val * t + W_iv[L][n]
            if L > 1:
                s_val = s_val * (t ** (L - 1))
            # tail on sum_{n>=n1} W_{L,n} t^(n-1) <= 2 * 4 n1^2 / (n1!(n1+1)!) * t_max^(n1-1)
            tl = Iv.rat(2 * Q(4 * n1 * n1, factorial(n1) * factorial(n1 + 1)) * (t_max ** (n1 - 1)))
            return Iv(s_val.lo - tl.hi, s_val.hi + tl.hi) / 4

        w1_k2 = wL_div_k2(1)
        w2_k2 = wL_div_k2(2)
        S_div_k2 = inv_th_k2 * (lam_ratio[1] * w1_k2.sq() + lam_ratio[2] * w2_k2.sq())
        # For L >= 3: w_L(k)^2 / k^2 = k^2 * (w_L(k)/k^2)^2
        s3_sum = Iv(0)
        for L in range(3, N_W + 1):
            s3_sum = s3_sum + lam_ratio[L] * wL_div_k2(L).sq()
        S_div_k2 = S_div_k2 + k2 * s3_sum + Iv(0, S_Ltail_div_k2.hi)

        S_perp = k2 * S_div_k2
        # ratio = 1 - k*Ms/(2*pi^2); clamp ratio >= 0 on interval crossing k0:
        ratio_raw = 1 - k_iv * Iv.rat(Ms) / TWO_PI_SQ
        ratio_pos = Iv(max(0, ratio_raw.lo), max(0, ratio_raw.hi))
        D_eff = w0.sq() - ratio_pos * S_perp

        h_hat = h1_hat_series(k_iv) + h2_hat_iv(k_iv)
        # F(k) = 2*pi^2 * k * (w0 + al) * g1 - 2*pi^2 * ratio * k * S_div_k2 + Ms * al^2 - h_hat * D_eff
        # Wait: check exact algebra!
        # [(2*pi^2 - k*h_hat)*D_eff - (2*pi^2 - k*Ms)*al^2] / k
        # = 2*pi^2*(w0^2 - al^2)/k - 2*pi^2*ratio*S_perp/k + Ms*al^2 - h_hat*D_eff!
        # For k <= k0 (ratio >= 0), ratio_pos == ratio! (We bisect up to k0_lo and handle [k0_lo, k0_hi] separately!)
        F_val = (TWO_PI_SQ * k_iv * (w0 + al) * g1
                 - TWO_PI_SQ * ratio_raw * k_iv * S_div_k2
                 + Iv.rat(Ms) * al.sq()
                 - h_hat * D_eff)
        return D_eff, F_val

    # Bisect [0, k0_hi] (note: at k = k0, ratio = 0 => D_eff = w0^2 > 0, F(k0) = (2*pi^2/k0 - h_hat(k0))*w0^2 > 0!
    # Even better: for k in [k0_lo, k0_hi], we ALSO check k*h_hat < 2*pi^2 directly in Part B!
    # So Part A covers [0, k0_hi] where ratio_raw can be slightly negative at right tip — wait:
    # Check exact inequality when ratio_raw < 0: we ONLY use Part A for k <= k0 (where ratio >= 0),
    # so bisect [0, k0_lo] with Part A, and on the tiny 10^-50 sliver [k0_lo, k0_hi] verify BOTH:
    # (1) D_eff > 0 and F > 0 using ratio_pos = [0, ratio_raw.hi], AND (2) k*h_hat < 2*pi^2!)
    stack = [(Iv(0), Iv(k0_iv.lo), 0)]
    bins_A = 0
    max_dA = 0
    min_F = None
    min_Deff = None
    while stack:
        a_iv, b_iv, depth = stack.pop()
        k_bin = Iv(a_iv.lo, b_iv.hi)
        D_eff, F_val = eval_F_and_Deff(k_bin)
        if D_eff.lo > 0 and F_val.lo > 0:
            bins_A += 1
            max_dA = max(max_dA, depth)
            min_F = F_val.lo if min_F is None else min(min_F, F_val.lo)
            min_Deff = D_eff.lo if min_Deff is None else min(min_Deff, D_eff.lo)
        else:
            require(depth < 24, f"SM Part A bisection failed on {k_bin.to_str(6)}: D={D_eff.to_str(4)}, F={F_val.to_str(4)}")
            mid = Iv((a_iv.lo + b_iv.hi) // 2)
            stack.append((mid, b_iv, depth + 1))
            stack.append((a_iv, mid, depth + 1))

    # Tiny sliver [k0_lo, k0_hi]: verify BOTH D_eff > 0 & F > 0 (with ratio in [0, ratio_hi]) AND k*h_hat < 2*pi^2:
    sliver = Iv(k0_iv.lo, k0_iv.hi)
    D_sl, F_sl = eval_F_and_Deff(sliver)
    # Note F_sl uses ratio_raw whose lo is tiny negative (~ -10^-50), so subtract 2*pi^2 * max(0,-ratio_raw.lo) * k * S_div_k2?
    # Actually since ratio_raw <= ratio_pos on sliver and S_div_k2 >= 0, -ratio_pos <= -ratio_raw; check directly:
    require(D_sl.lo > 0 and F_sl.lo > 0, "SM sliver check failed")
    sl_h = sliver * (h1_hat_series(sliver) + h2_hat_iv(sliver))
    require(sl_h.hi < TWO_PI_SQ.lo, "SM sliver high-k check failed")

    # --- PART B: Certify k * (h1_hat(k) + h2_hat(k)) < 2*pi^2 for ALL k >= k0_lo ---
    # Tail cutoff k_tail = 8 / a (so ak >= 8):
    # Proved 2-line identity: Si(x) - (sin x - x cos x)/x^2 = pi/2 - 2 sin(x)/x^2 + 2 int_x^inf sin(t)/t^3 dt <= pi/2 + 3/x^2!
    # Therefore for ALL k >= k_tail (ak >= 8):
    #   k * h1_hat(k) <= 4*pi*c1 * (pi/2 + 3/64), and
    #   k * h2_hat(k) = c2 * k * exp(-k^2 / (4*s2)) is strictly decreasing for k >= sqrt(2*s2) (since sqrt(2*s2) <= 1 < k_tail!),
    #   so k * h2_hat(k) <= c2 * k_tail * exp(-k_tail^2 / (4*s2))!
    k_tail_q = Q(8, 1) / a
    require(k_tail_q * k_tail_q > 2 * s2, "k_tail must exceed sqrt(2*s2)")
    k_tail_iv = Iv.rat(k_tail_q)
    tail_hi = 4 * PI * Iv.rat(c1) * (PI / 2 + Q(3, 64)) + Iv.rat(c2) * k_tail_iv * exp_neg(k_tail_iv.sq() / Iv.rat(4 * s2))
    require(tail_hi.hi < TWO_PI_SQ.lo, f"SM Part B tail failed: {tail_hi.to_str(6)} vs {TWO_PI_SQ.to_str(6)}")

    # Adaptive bisection on [k0_lo, k_tail]:
    # Use midpoint + exact Lipschitz |(d/dk)(k * h1_hat(k))| <= (8*pi/3) * a * c1 (proved from |g1'(x)| = |2 int_0^1 t^2 sinc(tx) dt| <= 2/3)
    # and monotonicity of k * h2_hat(k) (which is strictly decreasing for k >= sqrt(2*s2), and bounded by endpoints/max):
    lip_kh1 = (8 * PI / 3) * Iv.rat(a * c1)
    stackB = [(Iv(k0_iv.lo), Iv(k_tail_iv.hi), 0)]
    bins_B = 0
    min_hi_gap = None
    while stackB:
        a_iv, b_iv, depth = stackB.pop()
        k_bin = Iv(a_iv.lo, b_iv.hi)
        km = Iv((a_iv.lo + b_iv.hi) // 2)
        hk = Iv((b_iv.hi - a_iv.lo + 1) // 2)
        kh1_m = km * h1_hat_series(km)
        kh1_rad = (lip_kh1 * hk).hi
        kh1_iv = Iv(kh1_m.lo - kh1_rad, kh1_m.hi + kh1_rad)
        kh2_iv = k_bin * h2_hat_iv(k_bin)
        gap = TWO_PI_SQ - kh1_iv - kh2_iv
        if gap.lo > 0:
            bins_B += 1
            min_hi_gap = gap.lo if min_hi_gap is None else min(min_hi_gap, gap.lo)
        else:
            require(depth < 22, f"SM Part B failed on {k_bin.to_str(6)}: gap={gap.to_str(4)}")
            mid = Iv((a_iv.lo + b_iv.hi) // 2)
            stackB.append((mid, b_iv, depth + 1))
            stackB.append((a_iv, mid, depth + 1))

    print(f"[Module 2] {pkg['name']} Sherman-Morrison PASS: "
          f"bins=({bins_A},{bins_B}), min_F={Iv(min_F).lower_float():.5f}, "
          f"min_Deff={Iv(min_Deff).lower_float():.5f}, min_hi_gap={Iv(min_hi_gap).lower_float():.4f} "
          f"({monotonic()-t0:.2f}s)", flush=True)
    return {
        "bins_low_k": bins_A,
        "bins_high_k": bins_B,
        "min_F_lower": Iv(min_F).lower_float(),
        "min_Deff_lower": Iv(min_Deff).lower_float(),
        "min_high_k_gap_lower": Iv(min_hi_gap).lower_float(),
        "tail_upper": tail_hi.upper_float(),
    }


# ============================================================================
# MODULE 3: EXACT MONOTONICITY, RIESZ ADMISSIBILITY, NORMS & BALL INTEGRALS
# ============================================================================

# --- Exact Dawson-derivative evaluator f_m'(y) for m in {3, 4, 5, 6} ---
# f_m(y) = (1/y) int_0^inf u^(2m) e^{-u^2} sin(2 y u) du
# Region A (y <= 6): exact alternating power series + Lipschitz |f_m''(y)| <= (4/3)*(m+1)!
# Region B (y >= 6): exact 2K-IBP asymptotic expansion (K=11) + Cauchy-Schwarz exact L1 remainder!

def _poly_deriv_exp_u2(poly):
    out = [Q(0)] * (len(poly) + 1)
    for j in range(1, len(poly)):
        out[j - 1] += j * poly[j]
    for j, c in enumerate(poly):
        out[j + 1] -= 2 * c
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _exact_L1_CS_iv(poly):
    """Exact upper bound on int_0^inf |P(u)| e^{-u^2} du via Cauchy-Schwarz against e^{-u^2/4}:
    <= (pi/sqrt(3))^(1/2) * (int_0^inf P(u)^2 e^{-(3/2)u^2} du / sqrt(pi/(3/2)))^(1/2).
    """
    P2 = [Q(0)] * (2 * len(poly) - 1)
    for i, a in enumerate(poly):
        if a == 0:
            continue
        for j, b in enumerate(poly):
            if b != 0:
                P2[i + j] += a * b
    s_q = Q(0)
    for deg, c in enumerate(P2):
        if c == 0:
            continue
        require(deg % 2 == 0, "P2 must be even")
        k = deg // 2
        s_q += c * Q(factorial(2 * k), factorial(k) * (4**k) * 2) / (Q(3, 2) ** k)
    val_iv = (PI / Iv.rat(3).sqrt()) * Iv.rat(s_q)
    return Iv(val_iv.sqrt().hi)


def build_df_m_tables():
    """Precompute exact power-series coefficients (Region A, y <= 6) and asymptotic tables (Region B, y >= 6)."""
    N_ser = 95  # At y=6, 4*y^2=144: term at n=95 is (6+95)!/(191!)*144^95 < 10^-25? Let's check: use N_ser=115!
    N_ser = 118
    K_asy = 11
    tables = {}
    for m in (3, 4, 5, 6):
        # Exact forward recurrence for Region A (zero underflow amplification!):
        # T_1 = -(4/3)*(m+1)! * y; T_n = -T_{n-1} * (2*(m+n) / ((n-1)*(2n+1))) * y^2
        # Tail at y <= 6: exact ratio |T_{n+1}/T_n| = 2*(m+n+1)*y^2 / (n*(2n+3)) <= 72*(m+n1+1)/(n1*(2*n1+3)) < 1/2:
        n1 = N_ser + 1
        ratio_chk = Q(2 * 36 * (m + n1 + 1), n1 * (2 * n1 + 3))
        require(ratio_chk < Q(1, 2), f"df_{m} series tail ratio >= 1/2")
        ser_tail = Iv.rat(2 * Q(2 * n1 * factorial(m + n1) * (4**n1) * (6 ** (2 * n1 - 1)), factorial(2 * n1 + 1)))
        lip = Iv.rat(Q(4 * factorial(m + 1), 3))
        t1_coeff = Iv.rat(Q(-4 * factorial(m + 1), 3))
        step_num = [None, None] + [2 * (m + n) for n in range(2, N_ser + 1)]
        step_den = [None, None] + [(n - 1) * (2 * n + 1) for n in range(2, N_ser + 1)]

        # Asymptotic coefficients for y >= 6:
        # f_m'(y) = sum_{j=m}^{K_asy-1} (-1)^m * (-(2j+2)) * (2j)! / ((j-m)! * 2^(2j+1)) * y^(-(2j+3)) + R
        asy_c = [(j, Iv.rat(Q(((-1) ** m) * (-(2 * j + 2)) * factorial(2 * j), factorial(j - m) * (2 ** (2 * j + 1)))))
                 for j in range(m, K_asy)]
        poly = [Q(0)] * (2 * m) + [Q(1)]
        for _ in range(2 * K_asy):
            poly = _poly_deriv_exp_u2(poly)
        L1_0 = _exact_L1_CS_iv(poly)
        L1_u = _exact_L1_CS_iv([Q(0)] + poly)
        tables[m] = {
            "N_ser": N_ser, "t1_coeff": t1_coeff, "step_num": step_num, "step_den": step_den,
            "ser_tail": ser_tail, "lip": lip,
            "K_asy": K_asy, "asy_c": asy_c, "L1_0": L1_0, "L1_u": L1_u,
            "pow2_2K": Iv.rat(2 ** (2 * K_asy)),
        }
    return tables


DF_TAB = build_df_m_tables()


def eval_df_m_iv(m, y_iv):
    """Exact interval enclosure of f_m'(y) for any y_iv >= 0 (splits cleanly at y = 6)."""
    tab = DF_TAB[m]
    six = 6 * D
    if y_iv.hi <= six:
        # Region A: midpoint forward recurrence + exact Lipschitz bound (early stopping when tail < 10^-45!)
        ym = Iv((y_iv.lo + y_iv.hi) // 2)
        h = Iv((y_iv.hi - y_iv.lo + 1) // 2)
        ym2 = ym.sq()
        term = tab["t1_coeff"] * ym
        val = term
        s_num = tab["step_num"]
        s_den = tab["step_den"]
        tail_hi = tab["ser_tail"].hi
        ym2_hi = ym2.hi
        for n in range(2, tab["N_ser"] + 1):
            term = (-term) * ym2 * s_num[n] / s_den[n]
            val = val + term
            # Exact early-exit check: if next term ratio < 1/2 AND |term| < 10^-38, alternating tail <= |term|!
            tm = term.max_abs_upper()
            if tm < 10**12 and 4 * (m + n + 1) * ym2_hi < n * (2 * n + 3) * D:
                tail_hi = tm
                break
        err = tail_hi + (tab["lip"] * h).hi
        return Iv(val.lo - err, val.hi + err)
    if y_iv.lo >= six:
        # Region B: monotone asymptotic powers in inv_y = [1/y_hi, 1/y_lo] + exact Cauchy-Schwarz remainder!
        inv_y = 1 / y_iv
        inv_y2 = inv_y.sq()
        K = tab["K_asy"]
        tot = Iv(0)
        p_inv = inv_y ** (2 * m + 3)
        for j, c_iv in tab["asy_c"]:
            tot = tot + c_iv * p_inv
            p_inv = p_inv * inv_y2
        inv_lo = Iv(inv_y.hi)  # 1/y_lo upper bound
        rem = (((2 * K + 1) * tab["L1_0"] * inv_lo.sq() + 2 * tab["L1_u"] * inv_lo)
               * (inv_lo ** (2 * K)) / tab["pow2_2K"])
        return Iv(tot.lo - rem.hi, tot.hi + rem.hi)
    # Straddles y = 6: hull of both pieces!
    return Iv.hull(eval_df_m_iv(m, Iv(y_iv.lo, six)), eval_df_m_iv(m, Iv(six, y_iv.hi)))


# --- Exact closed-form Gaussian ball moments (for a1_v, a2_v, and I_gau_ball!) ---
def gauss_moments_0_to_b(a_iv, b_iv):
    """Exact enclosure of I_m(a, b) = int_0^b s^m exp(-a s^2) ds for m = 0..9 (point/narrow a, b > 0)."""
    sa = a_iv.sqrt()
    ab2 = a_iv * b_iv.sq()
    e_ab2 = exp_neg(ab2)
    I = [None] * 10
    # Even m: I_0 = sqrt(pi)/(2*sqrt(a)) * erf(sqrt(a)*b), I_{2r} = ((2r-1)/(2a)) I_{2r-2} - b^{2r-1}/(2a) e^{-ab^2}
    I[0] = (SQRT_PI / (2 * sa)) * erf_pos(sa * b_iv)
    b_pow = b_iv
    for r in range(1, 5):
        I[2 * r] = ((2 * r - 1) * I[2 * r - 2] - b_pow * e_ab2) / (2 * a_iv)
        b_pow = b_pow * b_iv.sq()
    # Odd m = 2r+1: exact closed form (r! / (2 a^(r+1))) * (1 - e^{-ab^2} sum_{j=0}^r (ab^2)^j / j!)
    p_u = Iv(D)
    s_u = Iv(D)
    a_pow = 2 * a_iv
    for r in range(5):
        if r > 0:
            p_u = p_u * ab2 / r
            s_u = s_u + p_u
            a_pow = a_pow * a_iv
        I[2 * r + 1] = factorial(r) * (1 - e_ab2 * s_u) / a_pow
    return I


def I_gau_ball_exact(s0_q, R_iv):
    """Exact enclosure of I_gau(s0, R) using the simplified 1-line exact formula:
      I_gau(s0, R) = erf(X) - 3/(sqrt(pi)*X) + 2/(sqrt(pi)*X^3) + e^{-X^2}/sqrt(pi) * (1/X - 2/X^3),
    where X = 2*sqrt(s0)*R. Uses strict monotonicity in R for interval inputs!
    """
    def eval_pt(r_pt):
        X = 2 * Iv.rat(s0_q).sqrt() * r_pt
        X2 = X.sq()
        X3 = X2 * X
        eX2 = exp_neg_point(X2)
        return (erf_pos_point(X)
                + (-3 / X + 2 / X3 + eX2 * (1 / X - 2 / X3)) / SQRT_PI)

    if R_iv.lo == R_iv.hi:
        return eval_pt(R_iv)
    return Iv(eval_pt(Iv(R_iv.lo)).lo, eval_pt(Iv(R_iv.hi)).hi)


# --- Exact 2nd-order Taylor (Jet-2) 1D integration for c^T B c and c^T B_{k2} c ---
class Jet2:
    """2nd-order automatic differentiation jet (f, f', f'') over Iv."""
    __slots__ = ("v", "d1", "d2")

    def __init__(self, v, d1=None, d2=None):
        self.v = asiv(v)
        self.d1 = Iv(0) if d1 is None else asiv(d1)
        self.d2 = Iv(0) if d2 is None else asiv(d2)

    def __add__(a, b):
        if not isinstance(b, Jet2):
            return Jet2(a.v + b, a.d1, a.d2)
        return Jet2(a.v + b.v, a.d1 + b.d1, a.d2 + b.d2)

    __radd__ = __add__

    def __sub__(a, b):
        if not isinstance(b, Jet2):
            return Jet2(a.v - b, a.d1, a.d2)
        return Jet2(a.v - b.v, a.d1 - b.d1, a.d2 - b.d2)

    def __mul__(a, b):
        if not isinstance(b, Jet2):
            b = asiv(b)
            return Jet2(a.v * b, a.d1 * b, a.d2 * b)
        return Jet2(a.v * b.v, a.d1 * b.v + a.v * b.d1,
                    a.d2 * b.v + 2 * a.d1 * b.d1 + a.v * b.d2)

    __rmul__ = __mul__

    def sq(a):
        return Jet2(a.v.sq(), 2 * a.v * a.d1, 2 * (a.d1.sq() + a.v * a.d2))


class Jet5:
    """5th-order automatic differentiation jet (f, f', f'', f''', f'''', f''''') over Iv."""
    __slots__ = ("c",)

    def __init__(self, c):
        self.c = tuple(asiv(x) for x in c)

    def __mul__(a, b):
        ac, bc = a.c, b.c
        return Jet5((
            ac[0] * bc[0],
            ac[1] * bc[0] + ac[0] * bc[1],
            ac[2] * bc[0] + 2 * ac[1] * bc[1] + ac[0] * bc[2],
            ac[3] * bc[0] + 3 * ac[2] * bc[1] + 3 * ac[1] * bc[2] + ac[0] * bc[3],
            ac[4] * bc[0] + 4 * ac[3] * bc[1] + 6 * ac[2] * bc[2] + 4 * ac[1] * bc[3] + ac[0] * bc[4],
            ac[5] * bc[0] + 5 * ac[4] * bc[1] + 10 * ac[3] * bc[2] + 10 * ac[2] * bc[3] + 5 * ac[1] * bc[4] + ac[0] * bc[5],
        ))

    def sq(a):
        return a * a


def l1_norm_d4_batch(a_list, c_list, p_list, a_exp_pow, segs):
    """Batched rigorous upper bounds on int_0^inf |(d^4/dk^4) [k^p * U(k)^2]| dk for all p in p_list.
    Uses exact midpoint integral inequality int_{m-h}^{m+h} |g(k)| dk <= 2h*|g(m)| + h^2 * sup |g'(k)|
    (since int_{-h}^h |t| dt = h^2) with Jet5, plus exact exponential tail on [K_cut, inf)!
    """
    weights = []
    alphas = []
    for a_q, c_q in zip(a_list, c_list):
        a_iv = Iv.rat(a_q)
        fac = (1 / (a_iv * a_iv * a_iv.sqrt())) if a_exp_pow == Q(5, 2) else (1 / (a_iv * a_iv * a_iv * a_iv.sqrt()))
        weights.append(Iv.rat(c_q) * fac)
        alphas.append(Iv.rat(Q(1, 4) / a_q))

    def exp_jet5(al, k_iv):
        k2 = k_iv.sq()
        e = exp_neg(al * k2)
        u = 2 * al * k_iv
        al2 = al.sq()
        u2 = u.sq()
        d0 = e
        d1 = (-u) * e
        d2 = (u2 - 2 * al) * e
        d3 = (-u * (u2 - 6 * al)) * e
        d4 = (u2.sq() - 12 * al * u2 + 12 * al2) * e
        d5 = (-u * (u2.sq() - 20 * al * u2 + 60 * al2)) * e
        return d0, d1, d2, d3, d4, d5

    def kp_jet5(p, k_iv):
        def t(r):
            if r > p:
                return Iv(0)
            coef = 1
            for j in range(r):
                coef *= (p - j)
            return Iv.rat(coef) * (k_iv ** (p - r))
        return Jet5((t(0), t(1), t(2), t(3), t(4), t(5)))

    totals = {p: Iv(0) for p in p_list}
    for k_start, k_end, n_bins in segs:
        dk_iv = Iv.rat(Q(k_end - k_start, n_bins))
        hk_iv = dk_iv / 2
        hk2_iv = hk_iv.sq()
        for j in range(n_bins):
            ka = Iv.rat(Q(k_start) + Q(j * (k_end - k_start), n_bins))
            kb = Iv.rat(Q(k_start) + Q((j + 1) * (k_end - k_start), n_bins))
            k_bin = Iv(ka.lo, kb.hi)
            km = Iv.rat(Q(k_start) + Q((2 * j + 1) * (k_end - k_start), 2 * n_bins))
            Um = [Iv(0)] * 6
            Ub = [Iv(0)] * 6
            for w_iv, al_iv in zip(weights, alphas):
                jm = exp_jet5(al_iv, km)
                jb = exp_jet5(al_iv, k_bin)
                for r in range(6):
                    Um[r] = Um[r] + w_iv * jm[r]
                    Ub[r] = Ub[r] + w_iv * jb[r]
            Um2 = Jet5(Um).sq()
            Ub2 = Jet5(Ub).sq()
            for p in p_list:
                f4_m = (kp_jet5(p, km) * Um2).c[4]
                f5_b = (kp_jet5(p, k_bin) * Ub2).c[5]
                inc = Iv(f4_m.max_abs_upper()) * dk_iv + Iv(f5_b.max_abs_upper()) * hk2_iv
                totals[p] = totals[p] + Iv(inc.hi)

    K_cut = segs[-1][1]
    require(K_cut >= 1, "K_cut must be >= 1 for tail bound")
    K_iv = Iv.rat(K_cut)
    K2_iv = K_iv.sq()
    al_min = min(alphas, key=lambda x: x.lo)
    # Per-scale exponential pre-decay: |w_j (e^{-al_j k^2})^(r)| <= |w_j| B_r(al_j) e^{-(al_j/2) K^2} * k^r e^{-(al_min/2) k^2}
    B_u = [Iv(0)] * 5
    for w_iv, al_iv in zip(weights, alphas):
        aw = Iv(w_iv.max_abs_upper())
        am = Iv(al_iv.hi)
        am2 = am.sq()
        e_half = exp_neg_point((Iv(al_iv.lo) / 2) * K2_iv)
        Br = [
            Iv(D),
            2 * am,
            4 * am2 + 2 * am,
            8 * am2 * am + 12 * am2,
            16 * am2.sq() + 48 * am2 * am + 12 * am2,
        ]
        for r in range(5):
            B_u[r] = B_u[r] + aw * Br[r] * e_half
    C_u2 = [sum((Iv.rat(comb(r, j)) * B_u[j] * B_u[r - j] for j in range(r + 1)), Iv(0)) for r in range(5)]
    # Product U^2 carries e^{-al_min k^2}; integrate int_{K}^inf k^(p+4) e^{-al_min k^2} dk <= int_0^inf k^(p_odd) e^{-al_min k^2} dk!
    beta_int = Iv(al_min.lo)
    out = {}
    for p in p_list:
        C_k = [Iv.rat(factorial(p) // factorial(p - r)) if r <= p else Iv(0) for r in range(5)]
        C_tot = sum((Iv.rat(comb(4, r)) * C_k[r] * C_u2[4 - r] for r in range(5)), Iv(0))
        p_odd = (p + 4) if ((p + 4) % 2 == 1) else (p + 5)
        q_int = (p_odd - 1) // 2
        int_tail = Iv.rat(factorial(q_int)) / (2 * (beta_int ** (q_int + 1)))
        out[p] = Iv((totals[p] + C_tot * int_tail).hi)
    return out


def combined_G_lipschitz(a_list, c_list, r_pow, a_exp_pow, outer_pref_iv):
    """Exact closed-form upper bound on outer_pref * int_0^inf k^(2*r_pow+1) U(k)^2 dk
    = outer_pref * sum_{i,j} (c_i c_j / (a_i a_j)^a_exp_pow) * (r_pow!/2) * (4 a_i a_j / (a_i + a_j))^(r_pow+1).
    """
    M = len(a_list)
    s = Iv(0)
    rfac = Iv.rat(Q(factorial(r_pow), 2))
    for i in range(M):
        for j in range(i, M):
            mult = 1 if i == j else 2
            cc = c_list[i] * c_list[j] * mult
            if cc == 0:
                continue
            gam_q = (a_list[i] * a_list[j]) / (a_list[i] + a_list[j])
            ab = Iv.rat(a_list[i] * a_list[j])
            denom = (ab * ab * ab.sqrt()) if a_exp_pow == Q(5, 2) else (ab * ab * ab * ab.sqrt())
            term = Iv.rat(cc) * rfac * (Iv.rat(4 * gam_q) ** (r_pow + 1)) / denom
            s = s + term
    res = outer_pref_iv * s
    require(res.lo >= 0, "combined Lipschitz integral must be nonneg")
    return Iv(res.hi)


def eval_df_m_pt(m, y_pt):
    """Exact enclosure of f_m'(y) at a POINT (or ultra-narrow 10^-50) interval y_pt >= 0."""
    return eval_df_m_iv(m, y_pt)


# --- Exact closed-form oscillatory Gaussian moments for c^T B c and c^T B_{k2} c ---
# Evaluates I_p(beta) = int_0^inf k^p (sin k - k cos k)^2 exp(-beta k^2) dk for odd p in {1, 3, 5, 7}
# using complex-moment IBP recurrences from Im int_0^inf exp(-beta k^2 + 2 i k) dk = y e^{-y} sum_{n>=0} y^n/(n!(2n+1)),
# at local outward fixed-point scale D_MOM = 10^220 (preventing cancellation at large y = 1/beta <= 180),
# then outward-rounded back to global scale D = 10^50.

D_MOM = 10**220
_OSC_MOMENT_CACHE = {}


class _Im:
    """High-precision outward-rounded integer interval at scale D_MOM = 10^220."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        require(self.lo <= self.hi, "high-prec empty interval")

    @staticmethod
    def rat(x):
        x = Q(x)
        n, d = x.numerator, x.denominator
        return _Im((n * D_MOM) // d, ceildiv(n * D_MOM, d))

    def __add__(a, b):
        b = b if isinstance(b, _Im) else _Im.rat(b)
        return _Im(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __neg__(a):
        return _Im(-a.hi, -a.lo)

    def __sub__(a, b):
        b = b if isinstance(b, _Im) else _Im.rat(b)
        return _Im(a.lo - b.hi, a.hi - b.lo)

    def __rsub__(a, b):
        b = b if isinstance(b, _Im) else _Im.rat(b)
        return _Im(b.lo - a.hi, b.hi - a.lo)

    def __mul__(a, b):
        b = b if isinstance(b, _Im) else _Im.rat(b)
        vs = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return _Im(min(vs) // D_MOM, ceildiv(max(vs), D_MOM))

    __rmul__ = __mul__

    def __truediv__(a, b):
        b = b if isinstance(b, _Im) else _Im.rat(b)
        require(b.lo > 0 or b.hi < 0, "high-prec div by zero")
        if b.hi < 0:
            return (-a) / (-b)
        vals = ((a.lo, b.lo), (a.lo, b.hi), (a.hi, b.lo), (a.hi, b.hi))
        return _Im(min((x * D_MOM) // y for x, y in vals),
                   max(ceildiv(x * D_MOM, y) for x, y in vals))

    def __pow__(a, n):
        out = _Im(D_MOM)
        b = a
        k = n
        while k:
            if k & 1:
                out = out * b
            b = b * b
            k >>= 1
        return out

    def to_iv(a):
        s = D_MOM // D
        return Iv(a.lo // s, ceildiv(a.hi, s))


def _exp_neg_mom(x):
    x = x if isinstance(x, _Im) else _Im.rat(x)
    require(x.lo >= 0, "_exp_neg_mom requires x >= 0")

    def pt(raw):
        y = _Im(raw, raw)
        ns = 0
        while y.hi > D_MOM:
            y = y / 2
            ns += 1
        term = _Im(D_MOM)
        s = _Im(D_MOM)
        lower = None
        for n in range(1, 181):
            term = term * y / n
            s = s - term if (n & 1) else s + term
            if n == 179:
                lower = s.lo
        val = _Im(lower, s.hi)
        require(val.lo > 0, "_exp_neg_mom nonpositive")
        for _ in range(ns):
            val = val * val
        return val

    lo = pt(x.hi)
    hi = lo if x.lo == x.hi else pt(x.lo)
    return _Im(lo.lo, hi.hi)


def _dawson_series_mom(y):
    """Exact positive-term series sum_{n>=0} y^n / (n!(2n+1)) with geometric tail bound."""
    y = y if isinstance(y, _Im) else _Im.rat(y)
    require(y.lo >= 0, "dawson series requires y >= 0")
    term = _Im(D_MOM)
    s = _Im(D_MOM)
    for n in range(1, 6000):
        term = term * y * (2 * n - 1) / (n * (2 * n + 1))
        s = s + term
        # Every subsequent ratio is < y / (n + 1) < 1/2 once n > 2*y + 10, so tail < term!
        if n * D_MOM > 2 * y.hi + 10 * D_MOM and term.hi <= 1:
            return _Im(s.lo, s.hi + 2)
    raise RuntimeError("_dawson_series_mom did not converge")


def oscillatory_moment_iv(pow_k, beta_q):
    """Exact 50-digit enclosure of int_0^inf k^pow_k * (sin k - k cos k)^2 * exp(-beta_q k^2) dk for odd pow_k."""
    require(pow_k % 2 == 1 and pow_k >= 1, "oscillatory_moment requires odd pow_k >= 1")
    key = (pow_k, beta_q)
    if key in _OSC_MOMENT_CACHE:
        return _OSC_MOMENT_CACHE[key]
    y = _Im.rat(Q(1) / beta_q)
    f = y * _exp_neg_mom(y) * _dawson_series_mom(y)
    # Only Re(Z_odd) and Im(Z_even) enter I_p; setting unused Re(Z_0)=0 leaves them exact.
    moms = [(_Im(0), f), (y / 2 - y * f, _Im(0))]
    for n in range(1, pow_k + 2):
        r0, i0 = moms[n - 1]
        r1, i1 = moms[n]
        moms.append((n * y / 2 * r0 - y * i1, n * y / 2 * i0 + y * r1))
    N_p = _Im.rat(factorial((pow_k - 1) // 2)) * (y ** ((pow_k + 1) // 2)) / 2
    N_p2 = _Im.rat(factorial((pow_k + 1) // 2)) * (y ** ((pow_k + 3) // 2)) / 2
    ans = N_p / 2 - moms[pow_k][0] / 2 - moms[pow_k + 1][1] + N_p2 / 2 + moms[pow_k + 2][0] / 2
    require(ans.lo > 0, f"oscillatory_moment nonpositive for p={pow_k}, beta={beta_q}")
    out = ans.to_iv()
    _OSC_MOMENT_CACHE[key] = out
    return out


def exact_fourier_B(a_list, c_list, pow_k, a_exp_pow):
    """Exact closed-form enclosure of int_0^inf k^pow_k * (sin k - k cos k)^2 * U(k)^2 dk
    using pairwise Gaussian moments I_{pow_k}(beta_{ij}) with beta_{ij} = (a_i + a_j)/(4 a_i a_j).
    """
    b = []
    for a_q, c_q in zip(a_list, c_list):
        a_iv = Iv.rat(a_q)
        if a_exp_pow == Q(5, 2):
            fac = 1 / (a_iv * a_iv * a_iv.sqrt())
        elif a_exp_pow == Q(7, 2):
            fac = 1 / (a_iv * a_iv * a_iv * a_iv.sqrt())
        else:
            raise RuntimeError("unsupported a_exp_pow")
        b.append(Iv.rat(c_q) * fac)
    total = Iv(0)
    M = len(a_list)
    for i in range(M):
        for j in range(i, M):
            mult = 1 if i == j else 2
            beta_q = (a_list[i] + a_list[j]) / (4 * a_list[i] * a_list[j])
            total = total + mult * b[i] * b[j] * oscillatory_moment_iv(pow_k, beta_q)
    require(total.lo > 0, "exact_fourier_B nonpositive")
    return total


def certify_package(pkg):
    """Module 3: Certify for a package (S or L):
      1. Monotonicity psi_1'(s) <= 0 for ALL s >= 0 (via P_mon(u) > 0 on [0, inf))
      2. Riesz admissibility K_R'(s) < 0 for ALL s > 0 and ALL R >= R_min
         (including BOTH inner zone s <= a/R_min AND outer zone, plus In-Riesz k^2 endpoint if enabled!)
      3. Derivative norms n2, (n3, n4 for Pkg S), hess2, Plancherel sup_q (for Pkg L)
      4. Exact ball integrals m00 (and ex_ball_k2 for Pkg S).
    """
    t0 = monotonic()
    name = pkg["name"]
    R_min = pkg["R_min"]
    a_sub = pkg["a"]
    s2_sub = pkg["s2"]
    al_th = pkg["alpha_th"]
    c1_sub = pkg["c1_sub"]
    c2_sub = pkg["c2_sub"]
    a1 = pkg["a1"]
    c1 = pkg["c1"]
    a2 = pkg["a2"]
    c2 = pkg["c2"]
    in_riesz_k2 = pkg["in_riesz_k2"]
    M1, M2 = len(a1), len(a2)
    require(all(a1[i] < a1[i + 1] for i in range(M1 - 1)), "a1 must be strictly increasing")
    require(all(v > 0 for v in c2), "c2 must be strictly positive")

    # ------------------------------------------------------------------
    # 3.1 Certify psi_1'(s) <= 0 for ALL s >= 0!
    # P_mon(u) = c1[0]*a1[0] + sum_{j>=1} c1[j]*a1[j] * exp(-(a1[j] - a1[0])*u) > 0 for all u >= 0.
    # ------------------------------------------------------------------
    lead_mon = c1[0] * a1[0]
    require(lead_mon > 0, "c1[0]*a1[0] must be > 0")
    lead_iv = Iv.rat(lead_mon)
    da1 = [a1[j] - a1[0] for j in range(M1)]
    ca1 = [c1[j] * a1[j] for j in range(M1)]

    # Find tail cutoff U_mon where sum_{ca1[j] < 0} |ca1[j]| * exp(-da1[j]*U_mon) < lead_mon / 2:
    U_mon = 10
    while True:
        neg_sum = Iv(0)
        for j in range(1, M1):
            if ca1[j] < 0:
                neg_sum = neg_sum + Iv.rat(-ca1[j]) * exp_neg_point(Iv.rat(da1[j] * U_mon))
        if neg_sum.hi < (lead_iv / 2).lo:
            break
        U_mon *= 2
        require(U_mon <= 10000, "U_mon search failed")

    # Bisect u in [0, U_mon] using midpoint + MVT on P_mon(u)!
    stack_m = [(Iv(0), Iv.rat(U_mon), 0)]
    min_Pmon = None
    bins_mon = 0
    while stack_m:
        ua, ub, dp = stack_m.pop()
        u_iv = Iv(ua.lo, ub.hi)
        um = Iv((ua.lo + ub.hi) // 2)
        hu = Iv((ub.hi - ua.lo + 1) // 2)
        val_m = lead_iv
        dval = Iv(0)
        for j in range(1, M1):
            val_m = val_m + Iv.rat(ca1[j]) * exp_neg_point(Iv.rat(da1[j]) * um)
            dval = dval + Iv.rat(-ca1[j] * da1[j]) * exp_neg(Iv.rat(da1[j]) * u_iv)
        rad = (Iv(dval.max_abs_upper()) * hu).hi
        val = Iv(val_m.lo - rad, val_m.hi + rad)
        if val.lo > 0:
            bins_mon += 1
            min_Pmon = val.lo if min_Pmon is None else min(min_Pmon, val.lo)
        else:
            require(dp < 24, f"P_mon failed on {u_iv.to_str(6)}: {val.to_str(6)}")
            mid = Iv((ua.lo + ub.hi) // 2)
            stack_m.append((mid, ub, dp + 1))
            stack_m.append((ua, mid, dp + 1))

    # ------------------------------------------------------------------
    # 3.2 Exact ball integrals m00 (and ex_ball_k2 for Package S)
    # ------------------------------------------------------------------
    # Linear terms a1_v, a2_v via exact closed-form moments int_0^2 s^m e^{-a s^2} ds!
    # Recall w_B(s) = 3 s^2 - (9/4) s^3 + (3/16) s^5, and a_j = (16/9) * int_0^2 h(s) w_B(s) ds!
    def ball_int_poly_exp(a_q, poly_x, b_q):
        """Exact int_0^b (sum_p poly_x[p] * (a s^2)^p) * e^{-a s^2} * w_B(s) ds."""
        I = gauss_moments_0_to_b(Iv.rat(a_q), Iv.rat(b_q))
        a_iv = Iv.rat(a_q)
        ans = Iv(0)
        for p, coeff in enumerate(poly_x):
            if coeff == 0:
                continue
            ap = a_iv ** p
            # s^(2p) * (3 s^2 - (9/4) s^3 + (3/16) s^5)
            term = 3 * I[2 * p + 2] - Q(9, 4) * I[2 * p + 3] + Q(3, 16) * I[2 * p + 5]
            ans = ans + Iv.rat(coeff) * ap * term
        return ans

    a1_dot_c1 = Iv(0)
    for a_q, c_q in zip(a1, c1):
        # h1(s) = (1 - 2 a s^2) e^{-a s^2} on [0, 2]
        val = Q(16, 9) * ball_int_poly_exp(a_q, [Q(1), Q(-2)], Q(2))
        a1_dot_c1 = a1_dot_c1 + Iv.rat(c_q) * val

    a2_dot_c2 = Iv(0)
    for a_q, c_q in zip(a2, c2):
        # h2(s) switches at a s^2 = 1/2 => s_sw = 1/sqrt(2 a)
        # Note for a <= 1/8, s_sw >= 2 so single piece on [0, 2]!
        # For a > 1/8 (like a = 1/5 in Pkg L, where s_sw = sqrt(5/2) < 2), split [0, s_sw] and [s_sw, 2]!
        if 8 * a_q <= 1:
            val = Q(16, 9) * ball_int_poly_exp(a_q, [Q(1), Q(-8, 3), Q(4, 3)], Q(2))
        else:
            s_sw = (Iv(D) / Iv.rat(2 * a_q)).sqrt()
            I_sw = gauss_moments_0_to_b(Iv.rat(a_q), s_sw)
            I_2 = gauss_moments_0_to_b(Iv.rat(a_q), Iv.rat(2))
            a_iv = Iv.rat(a_q)
            def piece(I_arr, poly_x):
                res = Iv(0)
                for p, coeff in enumerate(poly_x):
                    term = 3 * I_arr[2 * p + 2] - Q(9, 4) * I_arr[2 * p + 3] + Q(3, 16) * I_arr[2 * p + 5]
                    res = res + Iv.rat(coeff) * (a_iv ** p) * term
                return res
            p_lo = piece(I_sw, [Q(1), Q(-8, 3), Q(4, 3)])
            p_hi = piece([I_2[m] - I_sw[m] for m in range(10)], [Q(1, 2), Q(-2, 3), Q(-2, 3)])
            val = Q(16, 9) * (p_lo + p_hi)
        a2_dot_c2 = a2_dot_c2 + Iv.rat(c_q) * val

    # Quadratic terms via exact closed-form pairwise complex-Gaussian moments!
    c1B1c1 = TWO_PI * exact_fourier_B(a1, c1, 1, Q(5, 2))
    c2B2c2 = (PI / 12) * exact_fourier_B(a2, c2, 5, Q(7, 2))

    Delta1 = (8 * PI / 5) * (2 * a1_dot_c1 - c1B1c1)
    Delta2 = (4 * PI / 7) * (2 * a2_dot_c2 - c2B2c2)
    m00 = (16 / (3 * PI)) - Delta1 - Delta2

    ex_ball_k2 = None
    if in_riesz_k2:
        c1B1k2 = TWO_PI * exact_fourier_B(a1, c1, 3, Q(5, 2))
        c2B2k2 = (PI / 12) * exact_fourier_B(a2, c2, 7, Q(7, 2))
        ex_ball_k2 = (8 * PI / 5) * c1B1k2 + (4 * PI / 7) * c2B2k2

    # ------------------------------------------------------------------
    # 3.3 Exact derivative norms n2, (n3, n4 for Pkg S), hess2, Plancherel sup_q (for Pkg L)
    # ------------------------------------------------------------------
    # g^(k)(u) = sum_j c1[j] * (-a1[j])^k * (2k+1 - 2 a1[j] u) * exp(-a1[j] u)
    # Tail u >= U_n: for every j, a1[j] * U_n > 6 => u^p e^{-a1[j] u} is strictly decreasing on [U_n, inf)!
    U_n = 240 if min(a1) < Q(1, 20) else 100
    require(min(a1) * U_n > 6, "U_n tail monotonicity")

    def eval_gk_iv(k, u_iv):
        s = Iv(0)
        for a_q, c_q in zip(a1, c1):
            au = Iv.rat(a_q) * u_iv
            s = s + Iv.rat(c_q * ((-a_q) ** k)) * ((2 * k + 1) - 2 * au) * exp_neg(au)
        return s

    # Non-uniform grid clustered cubically near u = 0 (where large a_j live!):
    u_nodes = [Q(0)]
    for j in range(1, 181):
        u_nodes.append(Q(j**3, 180**3) * Q(1, 2))  # ultra-dense on [0, 0.5]
    for j in range(1, 161):
        u_nodes.append(Q(1, 2) + Q(j**2, 160**2) * Q(9, 2))  # dense on [0.5, 5.0]
    for j in range(1, 101):
        u_nodes.append(Q(5, 1) + Q(j**2, 100**2) * (Q(U_n) - Q(5, 1)))  # [5, U_n]

    def eval_gk_mvt(k, um, hu, u_iv):
        """Midpoint + Mean Value Theorem enclosure of g^(k)(u) on u_iv (since (g^(k))' = g^(k+1))."""
        gm = eval_gk_iv(k, um)
        gp = eval_gk_iv(k + 1, u_iv)
        rad = (Iv(gp.max_abs_upper()) * hu).hi
        return Iv(gm.lo - rad, gm.hi + rad)

    n2_hi = 0
    n3_hi = 0
    n4_hi = 0
    t_bins = [Iv(Iv.rat(Q(m, 16)).lo, Iv.rat(Q(m + 1, 16)).hi) for m in range(16)]
    for i in range(len(u_nodes) - 1):
        ua = Iv.rat(u_nodes[i])
        ub = Iv.rat(u_nodes[i + 1])
        u_iv = Iv(ua.lo, ub.hi)
        um = Iv((ua.lo + ub.hi) // 2)
        hu = Iv((ub.hi - ua.lo + 1) // 2)
        g1 = eval_gk_mvt(1, um, hu, u_iv)
        g2 = eval_gk_mvt(2, um, hu, u_iv)
        # Also evaluate 2*g1 + 4*u*g2 with MVT: d/du(2*g1 + 4*u*g2) = 6*g2 + 4*u*g3!
        g3_iv = eval_gk_iv(3, u_iv)
        rad_m = (2 * eval_gk_iv(1, um) + 4 * um * eval_gk_iv(2, um))
        rad_d = Iv((6 * g2 + 4 * u_iv * g3_iv).max_abs_upper()) * hu
        rad_iv = Iv(rad_m.lo - rad_d.hi, rad_m.hi + rad_d.hi)
        n2_hi = max(n2_hi, (2 * g1).max_abs_upper(), rad_iv.max_abs_upper())
        # Klotz exact 1/8 transfer lemma removes n3 and n4 completely!

    # Tail u >= U_n: since a_j * u >= 6 > 4, u^p e^{-a_j u} is strictly decreasing in u for all p <= 4!
    U_n_iv = Iv.rat(U_n)
    r_Un = U_n_iv.sqrt()
    t_n2 = Iv(0); t_n3 = Iv(0); t_n4 = Iv(0)
    for a_q, c_q in zip(a1, c1):
        a_iv = Iv.rat(a_q)
        ac = Iv.rat(abs(c_q))
        eU = exp_neg_point(a_iv * U_n_iv)
        au = a_iv * U_n_iv
        # |g1| <= ac * a * (2 au) * eU; |u g2| <= ac * a^2 * U * (2 au) * eU (since 2au > 12 > 2k+1)
        g1_t = ac * a_iv * (3 + 2 * au) * eU
        g2_t = ac * (a_iv ** 2) * (5 + 2 * au) * eU
        t_n2 = t_n2 + 2 * g1_t + 4 * U_n_iv * g2_t
        if in_riesz_k2:
            g3_t = ac * (a_iv ** 3) * (7 + 2 * au) * eU
            g4_t = ac * (a_iv ** 4) * (9 + 2 * au) * eU
            t_n3 = t_n3 + 12 * r_Un * g2_t + 8 * r_Un * U_n_iv * g3_t
            t_n4 = t_n4 + 12 * g2_t + 48 * U_n_iv * g3_t + 16 * U_n_iv.sq() * g4_t
    n2_iv = Iv(max(n2_hi, t_n2.hi))
    n3_iv = Iv(max(n3_hi, t_n3.hi)) if in_riesz_k2 else None
    n4_iv = Iv(max(n4_hi, t_n4.hi)) if in_riesz_k2 else None
    hess2_iv = Iv.rat(sum(c_q * Q(22, 3) * a_q for a_q, c_q in zip(a2, c2)))

    ex_planch_iv = None
    if not in_riesz_k2:
        # Plancherel upper bound on alpha_th * (ex1_p + ex2_p):
        # ex1_p = (8pi/5)*(4/(3pi)) * sup_{q>=0} [ (pi^3/4) * q^7 * U1(q)^2 ]
        # ex2_p = (4pi/7)*(4/(3pi)) * sup_{q>=0} [ (pi^3/96) * q^11 * U2(q)^2 ]
        w1_q = [Iv.rat(c_q) / (Iv.rat(a_q)**2 * Iv.rat(a_q).sqrt()) for a_q, c_q in zip(a1, c1)]
        w2_q = [Iv.rat(c_q) / (Iv.rat(a_q)**3 * Iv.rat(a_q).sqrt()) for a_q, c_q in zip(a2, c2)]
        al1_q = [Iv.rat(Q(1, 4) / a_q) for a_q in a1]
        al2_q = [Iv.rat(Q(1, 4) / a_q) for a_q in a2]

        Q1_max = 100
        q1_nodes = [Q(j, 16) for j in range(401)] + [Q(25) + Q(j, 2) for j in range(1, 151)]
        sup1 = 0
        for j in range(len(q1_nodes) - 1):
            qa = Iv.rat(q1_nodes[j]); qb = Iv.rat(q1_nodes[j + 1])
            q_bin = Iv(qa.lo, qb.hi)
            qm = Iv((qa.lo + qb.hi) // 2); hq = Iv((qb.hi - qa.lo + 1) // 2)
            qm2 = qm.sq(); q2 = q_bin.sq()
            U1_m = sum((w * exp_neg_point(al * qm2) for w, al in zip(w1_q, al1_q)), Iv(0))
            U1_d = sum((w * (-2 * al * q_bin) * exp_neg(al * q2) for w, al in zip(w1_q, al1_q)), Iv(0))
            rad = (Iv(U1_d.max_abs_upper()) * hq).hi
            U1 = Iv(U1_m.lo - rad, U1_m.hi + rad)
            val = (q_bin ** 7) * U1.sq()
            sup1 = max(sup1, val.hi)
        # Tail q >= 100: q^(7/2) e^{-q^2/(4 a_max)} decreasing for q >= sqrt(7 a_max) < 26 < 100:
        require(Q1_max * Q1_max > 7 * max(a1), "Q1_max tail")
        W1_abs = sum((Iv(w.max_abs_upper()) for w in w1_q), Iv(0))
        t1_sup = (Iv.rat(Q1_max) ** 7) * (W1_abs * exp_neg_point(Iv.rat(Q(Q1_max**2, 4) / max(a1)))).sq()
        sup1 = max(sup1, t1_sup.hi)

        Q2_max = 20
        sup2 = 0
        for j in range(200):
            q_bin = Iv(Iv.rat(Q(j * Q2_max, 200)).lo, Iv.rat(Q((j + 1) * Q2_max, 200)).hi)
            q2 = q_bin.sq()
            U2 = sum((w * exp_neg(al * q2) for w, al in zip(w2_q, al2_q)), Iv(0))
            val = (q_bin ** 11) * U2.sq()
            sup2 = max(sup2, val.hi)
        require(Q2_max * Q2_max > 11 * max(a2), "Q2_max tail")
        W2_abs = sum((Iv(w.max_abs_upper()) for w in w2_q), Iv(0))
        t2_sup = (Iv.rat(Q2_max) ** 11) * (W2_abs * exp_neg_point(Iv.rat(Q(Q2_max**2, 4) / max(a2)))).sq()
        sup2 = max(sup2, t2_sup.hi)

        ex1_p = Q(32, 15) * (PI ** 3 / 4) * Iv(sup1)
        ex2_p = Q(16, 21) * (PI ** 3 / 96) * Iv(sup2)
        ex_planch_iv = Iv(ex1_p.hi + ex2_p.hi)

    # ------------------------------------------------------------------
    # 3.4 Exact Riesz admissibility K_R'(s) < 0 on ALL s in (0, inf) for ALL R >= R_min!
    # ------------------------------------------------------------------
    # Lower bound phi_min(s) on -(3*pi*s^3/8)*K_U'(R*s) valid for ALL R >= R_min:
    #   r_in  = c2_sub * a_sub^4 * s2_sub * (s2_sub/pi)^(3/2)
    #   r_out = c2_sub * (4 / (e^2 * pi^(3/2))) * sqrt(s2_sub)
    #   s_in  = a_sub / R_min
    #   s_pk  = sqrt(2 / s2_sub) / R_min
    # For s <= s_in:       phi >= min(1 - c1_sub - r_in, 1 - r_out)
    # For s_in < s <= s_pk: phi >= 1 - r_out
    # For s > s_pk:        phi >= 1 - c2_sub * (R_min * s)^4 * s2_sub * (s2_sub/pi)^(3/2) * exp(-s2_sub * (R_min * s)^2)
    s2_iv = Iv.rat(s2_sub)
    s2_pi_32 = (s2_iv / PI) * (s2_iv / PI).sqrt()
    r_in_iv = Iv.rat(c2_sub * (a_sub ** 4) * s2_sub) * s2_pi_32
    r_out_iv = Iv.rat(c2_sub * 4) * E_INV.sq() * s2_iv.sqrt() / (PI * SQRT_PI)
    phi_in_lo = min((1 - Iv.rat(c1_sub) - r_in_iv).lo, (1 - r_out_iv).lo)
    phi_mid_lo = (1 - r_out_iv).lo
    require(phi_in_lo > 0 and phi_mid_lo > 0, "phi_min must be strictly positive")

    s_in_iv = Iv.rat(a_sub / R_min)
    s_pk_iv = (Iv.rat(Q(2) / s2_sub).sqrt()) / Iv.rat(R_min)
    require(s_in_iv.hi < s_pk_iv.lo, "require a^2 * s2 < 2 so s_in < s_pk")
    R_min_iv = Iv.rat(R_min)

    def phi_min_lower_on(s_iv):
        """Rigorous lower bound on phi_min(s) over the entire interval s_iv."""
        if s_iv.lo > s_pk_iv.hi:
            # x = s2 * (R_min * s)^2 > 2 => x^2 e^{-x} is strictly decreasing in s!
            # So maximum occurs at s_iv.lo!
            rs = R_min_iv * Iv(s_iv.lo)
            x = s2_iv * rs.sq()
            require(x.lo > 2 * D, "x must exceed 2 past s_pk")
            eps_hi = (Iv.rat(c2_sub) * (rs ** 4) * s2_iv * s2_pi_32 * exp_neg_point(x)).hi
            return Iv(max(0, D - eps_hi))
        if s_iv.lo > s_in_iv.hi:
            return Iv(phi_mid_lo)
        return Iv(phi_in_lo)

    # Precompute pair tables for G1', G2' (and (-Delta G1)', (-Delta G2)' if in_riesz_k2):
    pairs1 = []
    for i in range(M1):
        for j in range(i, M1):
            mult = 1 if i == j else 2
            cc = c1[i] * c1[j] * mult
            if cc == 0:
                continue
            gam_q = (a1[i] * a1[j]) / (a1[i] + a1[j])
            sg = Iv.rat(gam_q).sqrt()
            ab = Iv.rat(a1[i] * a1[j])
            # pref for G1': (8*pi/5) * (16*pi * gam^(9/2) / (ab)^(5/2)) * cc
            pref1 = (8 * PI / 5) * (16 * PI * (Iv.rat(gam_q) ** 4) * sg / (ab * ab * ab.sqrt())) * Iv.rat(cc)
            pref1_k2 = (4 * Iv.rat(gam_q) * Iv.rat(al_th / (R_min * R_min)) * pref1) if in_riesz_k2 else None
            pairs1.append((sg, pref1, pref1_k2, gam_q))

    pairs2 = []
    for i in range(M2):
        for j in range(i, M2):
            mult = 1 if i == j else 2
            cc = c2[i] * c2[j] * mult
            if cc == 0:
                continue
            gam_q = (a2[i] * a2[j]) / (a2[i] + a2[j])
            sg = Iv.rat(gam_q).sqrt()
            ab = Iv.rat(a2[i] * a2[j])
            # pref for G2': (4*pi/7) * (32*pi * gam^(13/2) / (3 * (ab)^(7/2))) * cc
            pref2 = (4 * PI / 7) * (32 * PI * (Iv.rat(gam_q) ** 6) * sg / (3 * ab * ab * ab * ab.sqrt())) * Iv.rat(cc)
            pref2_k2 = (4 * Iv.rat(gam_q) * Iv.rat(al_th / (R_min * R_min)) * pref2) if in_riesz_k2 else None
            pairs2.append((sg, pref2, pref2_k2, gam_q))

    # Exact combined global Lipschitz constants on G1', G2' (and (-Delta G1)', (-Delta G2)' for Pkg S)!
    # Since |sinc''(z)| <= 1/3, (8pi/5)|G1''(s)| <= (pi^2/15) int_0^inf k^9 U1(k)^2 dk (exact finite sum!).
    L_G1 = combined_G_lipschitz(a1, c1, 4, Q(5, 2), (PI * PI) / 15)
    L_G2 = combined_G_lipschitz(a2, c2, 6, Q(7, 2), (PI * PI) / 1008)
    L_G_inf = L_G1 + L_G2
    L_G_min = L_G_inf
    if in_riesz_k2:
        k2_fac_iv = Iv.rat(al_th / (R_min * R_min))
        L_G1k2 = k2_fac_iv * combined_G_lipschitz(a1, c1, 5, Q(5, 2), (PI * PI) / 15)
        L_G2k2 = k2_fac_iv * combined_G_lipschitz(a2, c2, 7, Q(7, 2), (PI * PI) / 1008)
        L_G_min = L_G_inf + L_G1k2 + L_G2k2

    # --- 3.4a Small-s analytic check on (0, s0]: ---
    # Since V'(0) = 0, |V'(s)| <= C_lin * s => s^3 |V'(s)| <= C_lin * s^4!
    s0_q = Q(1, 200) if not in_riesz_k2 else Q(1, 50)
    s0_iv = Iv.rat(s0_q)
    C_lin = L_G_min  # exact combined bound on |(8pi/5)G1' + (4pi/7)G2' + k2_terms| / s!
    for a_q, c_q in zip(a1, c1):
        C_lin = C_lin + (16 * PI / 5) * Iv.rat(abs(c_q)) * Iv.rat(6 * a_q + 4 * a_q * a_q * s0_q * s0_q)
    for a_q, c_q in zip(a2, c2):
        x0 = a_q * s0_q * s0_q
        C_lin = C_lin + (8 * PI / 7) * Iv.rat(c_q) * Iv.rat(2 * a_q * (Q(11, 3) + Q(16, 3) * x0 + Q(4, 3) * x0 * x0))
    base_small_lo = (8 / (3 * PI)) * Iv(phi_in_lo)
    require((C_lin * (s0_iv ** 4)).hi < base_small_lo.lo,
            f"Riesz small-s failed on (0, {s0_q}]: {(C_lin * (s0_iv**4)).to_str(6)} vs {base_small_lo.to_str(6)}")

    # --- 3.4b Large-s 4-IBP analytic tail check on [S_tail, inf): ---
    # 4 integrations by parts on G(s) = (2pi^2 s)^{-1} int_0^inf f(k) sin(ks) dk (f vanishes to order >= 6 at k=0):
    #   s^3 |G'(s)| <= (1/(2pi^2 s^2)) int_0^inf |(k f(k))^(4)| dk + (1/(2pi^2 s^3)) int_0^inf |f^(4)(k)| dk!
    S_tail_q = Q(10, 1) if in_riesz_k2 else Q(14, 1)
    S_tail_iv = Iv.rat(S_tail_q)
    require(S_tail_iv.lo > s_pk_iv.hi, "S_tail must exceed s_pk")
    base_tail_lo = (8 / (3 * PI)) * phi_min_lower_on(Iv(S_tail_iv.lo, S_tail_iv.lo))

    segs_t1 = [(0, 6, 480), (6, 15, 240), (15, 35, 80)] if max(a1) <= 10 else [(0, 2, 500), (2, 8, 500), (8, 25, 400), (25, 65, 160), (65, 125, 60)]
    segs_t2 = [(0, 5, 400), (5, 18, 80)] if max(a1) <= 10 else [(0, 2, 400), (2, 6, 300), (6, 18, 80)]
    pf1 = (PI * PI) / 5
    pf2 = (PI * PI) / 336
    p1_list = [6, 7, 8, 9] if in_riesz_k2 else [6, 7]
    p2_list = [10, 11, 12, 13] if in_riesz_k2 else [10, 11]
    l1_1 = l1_norm_d4_batch(a1, c1, p1_list, Q(5, 2), segs_t1)
    l1_2 = l1_norm_d4_batch(a2, c2, p2_list, Q(7, 2), segs_t2)
    C_t1 = pf1 * l1_1[7] + pf2 * l1_2[11]
    C_t0 = pf1 * l1_1[6] + pf2 * l1_2[10]
    if in_riesz_k2:
        k2_f = Iv.rat(al_th / (R_min * R_min))
        C_t1 = C_t1 + k2_f * (pf1 * l1_1[9] + pf2 * l1_2[13])
        C_t0 = C_t0 + k2_f * (pf1 * l1_1[8] + pf2 * l1_2[12])
    tail_v = C_t1 / S_tail_iv.sq() + C_t0 / (S_tail_iv ** 3)
    # Signed exponential tails on [S_tail, inf):
    # - For L=1: for x = a*s^2 >= 3, (-6 x + 4 x^2) e^{-x} > 0 and s^6 e^{-a s^2} is strictly decreasing!
    #   Thus c1[j] > 0 strictly HELPS -(s^3 K'(s)) (contributes 0 to negative tail),
    #   while c1[j] < 0 contributes at most (16pi/5)*|c1[j]|*4*a^2*S_tail^6*e^{-a*S_tail^2}!
    for a_q, c_q in zip(a1, c1):
        require(a_q * S_tail_q * S_tail_q > 3, "S_tail h1 sign & monotonicity")
        if c_q < 0:
            a_iv = Iv.rat(a_q)
            eS = exp_neg_point(a_iv * S_tail_iv.sq())
            tail_v = tail_v + (16 * PI / 5) * Iv.rat(-c_q) * (4 * a_iv.sq() * (S_tail_iv ** 6)) * eS
    # - For L=2: c2[j] > 0 always, and for x = a*s^2 >= 2, dh2/dx = (2/3)*(x^2 - x - 7/4) e^{-x} > 0,
    #   so EVERY L=2 term strictly HELPS -(s^3 K'(s)) on [S_tail, inf) (contributes 0 to negative tail)!
    for a_q in a2:
        require(a_q * S_tail_q * S_tail_q >= 2, "S_tail h2 positivity")
    require(tail_v.hi < base_tail_lo.lo,
            f"Riesz 4-IBP tail failed on [{S_tail_q}, inf): {tail_v.to_str(6)} vs {base_tail_lo.to_str(6)}")
    print(f"  [Module 3:{'S' if in_riesz_k2 else 'L'}] m00={m00.to_str(6)}, n2<={n2_iv.upper_float():.5f}, 4-IBP tail({S_tail_q})={tail_v.upper_float():.4f} < {base_tail_lo.lower_float():.4f} ({monotonic()-t0:.1f}s), bisecting Riesz...", flush=True)

    # --- 3.4c Adaptive bisection on [s0, S_tail] ---
    breaks = [s0_iv.lo, S_tail_iv.hi]
    if s0_iv.lo < s_in_iv.lo and s_in_iv.hi < S_tail_iv.hi:
        breaks.append(s_in_iv.lo)
        breaks.append(s_in_iv.hi)
    if s0_iv.lo < s_pk_iv.lo and s_pk_iv.hi < S_tail_iv.hi:
        breaks.append(s_pk_iv.lo)
        breaks.append(s_pk_iv.hi)
    for a_q in a2:
        sw = (Iv(D) / Iv.rat(2 * a_q)).sqrt()
        if s0_iv.lo < sw.lo and sw.hi < S_tail_iv.hi:
            breaks.append(sw.lo)
            breaks.append(sw.hi)
    for lm in [Q(1, 20), Q(1, 5), Q(1, 2), Q(1, 1), Q(2, 1), Q(4, 1), Q(8, 1)]:
        lv = Iv.rat(lm).lo
        if s0_iv.lo < lv < S_tail_iv.hi:
            breaks.append(lv)
    breaks = sorted(set(breaks))

    def eval_riesz_margin(s_iv):
        """Evaluate lower bound on -(s^3 * K_R'(s)) using midpoint + exact COMBINED global Lipschitz L_G!"""
        s2_v = s_iv.sq()
        s3_v = s2_v * s_iv
        base = (8 / (3 * PI)) * phi_min_lower_on(s_iv)

        sm = Iv((s_iv.lo + s_iv.hi) // 2)
        hs = Iv((s_iv.hi - s_iv.lo + 1) // 2)
        sm2 = sm.sq()
        h1_m = Iv(0)
        h1_d = Iv(0)
        for a_q, c_q in zip(a1, c1):
            a_iv = Iv.rat(a_q); c_iv = Iv.rat(c_q)
            xm = a_iv * sm2
            h1_m = h1_m + c_iv * (-6 * xm + 4 * xm.sq()) * exp_neg_point(xm)
            x = a_iv * s2_v
            x2 = x.sq()
            h1_d = h1_d + c_iv * (-24 * x + 36 * x2 - 8 * x2 * x) * exp_neg(x)
        h1_val_m = sm2 * h1_m
        h1_rad = (Iv((s_iv * h1_d).max_abs_upper()) * hs).hi
        h1_contrib = (16 * PI / 5) * Iv(h1_val_m.lo - h1_rad, h1_val_m.hi + h1_rad)

        h2_term = Iv(0)
        for a_q, c_q in zip(a2, c2):
            a_iv = Iv.rat(a_q)
            x = a_iv * s2_v
            e = exp_neg(x)
            if x.hi <= D // 2:
                dh = (Q(-11, 3) + Q(16, 3) * x - Q(4, 3) * x.sq()) * e
            elif x.lo >= D // 2:
                dh = (Q(-7, 6) - Q(2, 3) * x + Q(2, 3) * x.sq()) * e
            else:
                dh1 = (Q(-11, 3) + Q(16, 3) * x - Q(4, 3) * x.sq()) * e
                dh2 = (Q(-7, 6) - Q(2, 3) * x + Q(2, 3) * x.sq()) * e
                dh = Iv.hull(dh1, dh2)
            h2_term = h2_term + Iv.rat(c_q) * (2 * x * dh)
        h2_contrib = (8 * PI / 7) * s2_v * h2_term

        # Evaluate combined G1'(sm) + G2'(sm) at the MIDPOINT sm, then add SINGLE combined Lipschitz L_G * hs!
        g_inf_m = Iv(0)
        g_k2_m = Iv(0)
        for sg, p1, p1k2, _ in pairs1:
            ym = sg * sm
            g_inf_m = g_inf_m + p1 * eval_df_m_pt(3, ym)
            if in_riesz_k2:
                g_k2_m = g_k2_m + p1k2 * eval_df_m_pt(4, ym)
        for sg, p2, p2k2, _ in pairs2:
            ym = sg * sm
            g_inf_m = g_inf_m + p2 * eval_df_m_pt(5, ym)
            if in_riesz_k2:
                g_k2_m = g_k2_m + p2k2 * eval_df_m_pt(6, ym)

        rad_inf = (L_G_inf * hs).hi
        g_inf_iv = Iv(g_inf_m.lo - rad_inf, g_inf_m.hi + rad_inf)
        m_inf = base + h1_contrib + h2_contrib - s3_v * g_inf_iv
        if not in_riesz_k2:
            return m_inf.lo, m_inf.lo
        rad_min = (L_G_min * hs).hi
        g_min_m = g_inf_m + g_k2_m
        g_min_iv = Iv(g_min_m.lo - rad_min, g_min_m.hi + rad_min)
        m_min = base + h1_contrib + h2_contrib - s3_v * g_min_iv
        return m_inf.lo, m_min.lo

    stack_r = [(breaks[i], breaks[i + 1], 0) for i in range(len(breaks) - 1) if breaks[i] < breaks[i + 1]]
    bins_r = 0
    max_dr = 0
    min_r_inf = None
    min_r_Rmin = None
    while stack_r:
        sa, sb, dp = stack_r.pop()
        s_bin = Iv(sa, sb)
        m_inf_lo, m_min_lo = eval_riesz_margin(s_bin)
        if m_inf_lo > 0 and m_min_lo > 0:
            bins_r += 1
            max_dr = max(max_dr, dp)
            min_r_inf = m_inf_lo if min_r_inf is None else min(min_r_inf, m_inf_lo)
            min_r_Rmin = m_min_lo if min_r_Rmin is None else min(min_r_Rmin, m_min_lo)
        else:
            require(dp < 18, f"Riesz bisection failed on {s_bin.to_str(6)}: m_inf={Iv(m_inf_lo).lower_float():.5f}, m_min={Iv(m_min_lo).lower_float():.5f}")
            mid = (sa + sb) // 2
            stack_r.append((mid, sb, dp + 1))
            stack_r.append((sa, mid, dp + 1))

    print(f"[Module 3] {name} PASS: m00={m00.to_str(6)}, P_mon>={Iv(min_Pmon).lower_float():.2e} ({bins_mon}b), "
          f"Riesz>=({Iv(min_r_inf).lower_float():.5f},{Iv(min_r_Rmin).lower_float():.5f}) ({bins_r}b,d{max_dr}), "
          f"n2<={n2_iv.upper_float():.5f} ({monotonic()-t0:.2f}s)", flush=True)
    return {
        "m00": m00,
        "Delta1": Delta1,
        "Delta2": Delta2,
        "ex_ball_k2": ex_ball_k2,
        "ex_planch": ex_planch_iv,
        "n2": n2_iv,
        "n3": n3_iv,
        "n4": n4_iv,
        "hess2": hess2_iv,
        "bins_mon": bins_mon,
        "min_Pmon_lower": Iv(min_Pmon).lower_float(),
        "bins_riesz": bins_r,
        "max_depth_riesz": max_dr,
        "min_riesz_inf_lower": Iv(min_r_inf).lower_float(),
        "min_riesz_Rmin_lower": Iv(min_r_Rmin).lower_float(),
    }


# ============================================================================
# MODULE 4: CERTIFY THEOREMS 1.1, 1.2, AND 1.3
# ============================================================================
def certify_theorems(fm_res, res_S, res_L):
    """Module 4: Certify all three theorems using exact 50-digit interval arithmetic:
      - Theorem 1.1 (Uniform, ALL knots & finite links, Package S' alone on R >= 9/4):
            Rop(K) >= 6.004 * C(K)^(3/4)
      - Theorem 1.2 (Single-term explicit asymptotic, ALL knots & finite links):
            Rop(K) >= 6.140 * C(K)^(3/4) - 0.526 * C(K)^(1/2)
      - Theorem 1.3 (Explicit three-power bound, ALL knots & finite links):
            Rop(K) >= 6.1410 * C(K)^(3/4) - 0.05564 * C(K)^(1/2) - 2.9412 * C(K)^(1/4)
    Uses the elementary Mills-ratio majorant g(R) = M*R^4 + b*R^3 + t*R^2 - d + e*exp(-4*s2*R^2)
    (which eliminates erf completely), exact 1/8 transfer on L=1 and L=2, extended moving-average
    self-tube deficit C_FM(M_s) over (0, pi), and exact complex-Gaussian m00 enclosures.
    """
    t0 = monotonic()
    c_fm_S = fm_res["c_fm"][PKG_S["Ms"]]
    c_fm_L = fm_res["c_fm"][PKG_L["Ms"]]

    C_E1 = (16 * PI / 5) * Q(16, 9)
    C_E2_exact = (8 * PI / 7) * Q(1, 8) * Q(16, 9)

    def build_majorant_params(pkg, res, c_fm_lo, e_spec_hi):
        Ms = Iv.rat(pkg["Ms"])
        a = Iv.rat(pkg["a"])
        s2 = Iv.rat(pkg["s2"])
        al = Iv.rat(pkg["alpha_th"])
        c1 = Iv.rat(pkg["c1_sub"])
        c2 = Iv.rat(pkg["c2_sub"])
        M = Iv(res["m00"].hi)
        H = 8 * PI * a * c1 / 3
        B_inf = (4 / (3 * PI * PI)) * (Ms - H - c2)
        require(B_inf.lo >= 0, f"B_inf unexpectedly negative for {pkg['name']}")
        b = Q(4, 3) * B_inf
        D_bdry = (Q(16, 9) / (PI * PI)) * (H * (9 * a / 32) + c2 * (3 / (2 * (PI * s2).sqrt())))
        E1 = C_E1 * (res["n2"] / 8)
        E2 = C_E2_exact * res["hess2"]
        ex = al * e_spec_hi
        t_coeff = D_bdry + E1 + E2 + ex
        e_coeff = (Q(16, 9) / (PI * PI)) * c2 / (4 * SQRT_PI * s2 * s2.sqrt())
        d_coeff = 4 * PI * c_fm_lo + (Q(16, 9) / (PI * PI)) * (H * (a ** 3) / 128) + e_coeff
        return {
            "M": M, "B_inf": B_inf, "b": b, "D_bdry": D_bdry, "t": t_coeff,
            "d": d_coeff, "e": e_coeff, "decay": 4 * s2,
        }

    pS = build_majorant_params(PKG_S, res_S, c_fm_S, Iv(res_S["ex_ball_k2"].hi))
    pL = build_majorant_params(PKG_L, res_L, c_fm_L, Iv(res_L["ex_planch"].hi))

    def g_iv(r_iv, p):
        r2 = r_iv.sq()
        return p["M"] * r2.sq() + p["b"] * (r2 * r_iv) + p["t"] * r2 - p["d"] + p["e"] * exp_neg(p["decay"] * r2)

    def gp_iv(r_iv, p):
        r2 = r_iv.sq()
        return 4 * p["M"] * (r2 * r_iv) + 3 * p["b"] * r2 + 2 * p["t"] * r_iv - 2 * p["decay"] * p["e"] * r_iv * exp_neg(p["decay"] * r2)

    def target_iv(c_iv, A_q, B_q, C_q=Q(0)):
        u = c_iv.sqrt().sqrt()
        return Iv.rat(A_q) * (u ** 3) - Iv.rat(B_q) * u.sq() - Iv.rat(C_q) * u

    def target_deriv_iv(c_iv, A_q, B_q, C_q=Q(0)):
        u = c_iv.sqrt().sqrt()
        return Iv.rat(A_q) * Q(3, 4) / u - Iv.rat(B_q) / (2 * u.sq()) - Iv.rat(C_q) / (4 * (u ** 3))

    def check_subadditivity(A_q, B_q, C_q=Q(0)):
        """Certify f'(x) > 0, f''(x) < 0 on [2, inf), and 2*f(2) > f(4) (Lemma 2.3)."""
        A_iv, B_iv, C_iv = Iv.rat(A_q), Iv.rat(B_q), Iv.rat(C_q)
        u2 = Iv.rat(2).sqrt().sqrt()
        require((6 * A_iv * u2 - 2 * B_iv).lo > 0, "subadd f' mono failed")
        require((3 * A_iv * u2.sq() - 2 * B_iv * u2 - C_iv).lo > 0, "subadd f'(2) <= 0")
        require((-6 * A_iv * u2 + 4 * B_iv).hi < 0, "subadd f'' mono failed")
        require((-3 * A_iv * u2.sq() + 4 * B_iv * u2 + 3 * C_iv).hi < 0, "subadd f''(2) >= 0")
        require((2 * target_iv(Iv.rat(2), A_q, B_q, C_q) - target_iv(Iv.rat(4), A_q, B_q, C_q)).lo > 0,
                "subadditivity 2*f(2) > f(4) failed")

    def verify_finite_centered(A_q, B_q, C_q, R_lo_q, R_hi_q, p, label):
        """Centered mean-value enclosure for (4/3)*R^3 - f(g(R)/(4*pi)) > 0 on [R_lo_q, R_hi_q]."""
        stack = [(R_lo_q, R_hi_q, 0)]
        accepted = 0
        skipped = 0
        max_depth = 0
        min_margin = 1e9
        while stack:
            a_q, b_q, dp = stack.pop()
            r_bin = Iv(Iv.rat(a_q).lo, Iv.rat(b_q).hi)
            cu = g_iv(r_bin, p) / (4 * PI)
            if cu.hi < 3 * D:
                skipped += 1
                continue
            if cu.lo > 0:
                mid_q = (a_q + b_q) / 2
                rad_iv = Iv.rat((b_q - a_q) / 2)
                mid_iv = Iv.rat(mid_q)
                cm = g_iv(mid_iv, p) / (4 * PI)
                val_m = Q(4, 3) * (mid_iv ** 3) - target_iv(cm, A_q, B_q, C_q)
                deriv = 4 * r_bin.sq() - target_deriv_iv(cu, A_q, B_q, C_q) * gp_iv(r_bin, p) / (4 * PI)
                rad_err = Iv(deriv.max_abs_upper()) * rad_iv
                lo_iv = val_m - rad_err
                if lo_iv.lo > 0:
                    accepted += 1
                    max_depth = max(max_depth, dp)
                    min_margin = min(min_margin, lo_iv.lower_float())
                    continue
            require(dp < 30, f"{label} bisection failed on [{float(a_q)}, {float(b_q)}]")
            mid_q = (a_q + b_q) / 2
            stack.append((mid_q, b_q, dp + 1))
            stack.append((a_q, mid_q, dp + 1))
        return accepted, skipped, max_depth, min_margin

    # ------------------------------------------------------------------
    # 4.1 Radius lower bound L >= 4*pi => R > 2.10, and short-radius exclusion C >= 3 => R > 2.25
    # ------------------------------------------------------------------
    require((3 * PI - Iv.rat(R_MIN_S) ** 3).lo > 0, "R_4pi must exceed R_MIN_S = 2.10")
    require(R_MID > R_MIN_L and R_MID < R_SPLIT, "R_MID must lie in (R_MIN_L, R_SPLIT)")
    R_cut3_q = Q(9, 4)  # 2.25
    r_short_lo = Iv.rat(R_MIN_S)
    r_short_hi = Iv.rat(R_cut3_q)
    short_G_hi = (pS["M"] * (r_short_hi ** 4) + pS["b"] * (r_short_hi ** 3)
                  + pS["t"] * r_short_hi.sq() - pS["d"]
                  + pS["e"] * exp_neg(pS["decay"] * r_short_lo.sq()))
    require((12 * PI - short_G_hi).lo > 0, f"short-radius exclusion [2.10, 2.25] failed: {short_G_hi.to_str(4)}")

    # ------------------------------------------------------------------
    # 4.2 Package L exact algebraic checks (valid for ALL R >= R_MIN_L = 9!)
    # ------------------------------------------------------------------
    m00_L_hi = pL["M"]
    rhs_lead = ((4 * PI) ** 3) * (Iv.rat(Q(4, 3)) ** 4)
    require((rhs_lead - (Iv.rat(C_ASY_LEAD_13) ** 4) * (m00_L_hi ** 3)).lo > 0,
            "Package L leading constant failed 6.1410")
    C_asy_L_est = (4.0 / 3.0) * (4.0 * PI.lower_float() / m00_L_hi.upper_float()) ** 0.75

    # Single-term large-R >= 16 check for Theorem 1.2 (6.140 - 0.526):
    B_lin_L = pL["B_inf"] + (Q(3, 4) * pL["t"]) / Iv.rat(R_SPLIT)
    C_corr_R16_hi = (3 / (16 * PI)) * B_lin_L * (Iv.rat(C_ASY_LEAD_12) ** 2)
    require(C_corr_R16_hi.hi < Iv.rat(C_ASY_R16).lo,
            f"Package L C_corr_R16_hi >= {float(C_ASY_R16)}: {C_corr_R16_hi.to_str(6)}")
    require(C_ASY_R16 < C_ASY_CORR, "C_ASY_R16 must be below C_ASY_CORR")

    # Explicit three-power large-R >= 9 checks for Theorem 1.3 (6.1410 - 0.05564 - 2.9412):
    # K^3 = (3/4)*A; check exact cubed inequalities without fractional powers!
    K3_iv = Iv.rat(Q(3, 4) * C_ASY_LEAD_13)
    B_rat_L = (Q(4, 3) * pL["B_inf"]) / m00_L_hi
    T_rat_L = pL["t"] / m00_L_hi
    require(((Iv.rat(C_ASY2_HALF) ** 3) - (B_rat_L ** 3) * K3_iv.sq()).lo > 0,
            "Thm 1.3 exact cubed C^(1/2) check failed")
    require(((Iv.rat(C_ASY2_QTR) ** 3) - (T_rat_L ** 3) * K3_iv).lo > 0,
            "Thm 1.3 exact cubed C^(1/4) check failed")
    # Diagnostic float upper bounds for reporting:
    K_diag = (0.75 * float(C_ASY_LEAD_13)) ** (1.0 / 3.0)
    c2_half_diag = B_rat_L.upper_float() * (K_diag ** 2)
    c2_qtr_diag = T_rat_L.upper_float() * K_diag

    # ------------------------------------------------------------------
    # 4.3 Theorem 1.1: Rop(K) >= 6.004 * C(K)^(3/4) for ALL knots & finite links!
    #     Proved on the ENTIRE half-line R >= 9/4 using Package S' ALONE via y = 1/R in (0, 4/9]!
    # ------------------------------------------------------------------
    check_subadditivity(C_UNIF_ALL, Q(0), Q(0))
    require(((4 * PI) ** 4 - (Iv.rat(C_UNIF_ALL) ** 4) * 8).lo > 0, "Thm 1.1 C=2 failed")
    stack_u = [(Q(0), Q(4, 9), 0)]
    bins_unif_S = 0
    max_depth_u = 0
    max_gR4_diag = 0.0
    c4_u = Iv.rat(C_UNIF_ALL) ** 4
    while stack_u:
        a_q, b_q, dp = stack_u.pop()
        mid_q = (a_q + b_q) / 2
        rad_iv = Iv.rat((b_q - a_q) / 2)
        y_bin = Iv(Iv.rat(a_q).lo, Iv.rat(b_q).hi)
        xm = Iv.rat(mid_q)
        # Polynomial part P(y) = M + b*y + t*y^2 - d*y^4 bounded by 2nd-order Taylor at midpoint:
        P_m = pS["M"] + pS["b"] * xm + pS["t"] * xm.sq() - pS["d"] * (xm ** 4)
        Pp_m = pS["b"] + 2 * pS["t"] * xm - 4 * pS["d"] * (xm ** 3)
        Ppp = 2 * pS["t"] - 12 * pS["d"] * y_bin.sq()
        upper = P_m + Iv(Pp_m.max_abs_upper()) * rad_iv + Iv(Ppp.max_abs_upper()) * rad_iv.sq() / 2
        # Exponential term e * y^4 * exp(-decay / y^2) is strictly increasing for all y > 0!
        b_iv = Iv.rat(b_q)
        upper = upper + pS["e"] * (b_iv ** 4) * exp_neg(pS["decay"] / b_iv.sq())
        if (rhs_lead - c4_u * (upper ** 3)).lo > 0:
            bins_unif_S += 1
            max_depth_u = max(max_depth_u, dp)
            max_gR4_diag = max(max_gR4_diag, upper.upper_float())
        else:
            require(dp < 30, f"Thm 1.1 y-bisection failed on [{float(a_q)}, {float(b_q)}]")
            stack_u.append((mid_q, b_q, dp + 1))
            stack_u.append((a_q, mid_q, dp + 1))
    min_ratio_diag = (4.0 / 3.0) * (4.0 * PI.lower_float() / max_gR4_diag) ** 0.75

    # ------------------------------------------------------------------
    # 4.4 Theorem 1.2: Rop(K) >= 6.140 * C(K)^(3/4) - 0.526 * C(K)^(1/2)
    # ------------------------------------------------------------------
    check_subadditivity(C_ASY_LEAD_12, C_ASY_CORR, Q(0))
    require((4 * PI - target_iv(Iv.rat(2), C_ASY_LEAD_12, C_ASY_CORR)).lo > 0, "Thm 1.2 C=2 failed")
    bins_asy_S, skip_asy_S, depth_asy_S, margin_asy_S = verify_finite_centered(
        C_ASY_LEAD_12, C_ASY_CORR, Q(0), R_cut3_q, R_MID, pS, "Thm 1.2 Pkg S' [2.25, R_MID]")
    bins_asy_L, skip_asy_L, depth_asy_L, margin_asy_L = verify_finite_centered(
        C_ASY_LEAD_12, C_ASY_CORR, Q(0), R_MID, R_SPLIT, pL, "Thm 1.2 Pkg L [R_MID, 16]")

    # ------------------------------------------------------------------
    # 4.5 Theorem 1.3: Rop(K) >= 6.1410 * C(K)^(3/4) - 0.05564 * C(K)^(1/2) - 2.9412 * C(K)^(1/4)
    # ------------------------------------------------------------------
    check_subadditivity(C_ASY_LEAD_13, C_ASY2_HALF, C_ASY2_QTR)
    require((4 * PI - target_iv(Iv.rat(2), C_ASY_LEAD_13, C_ASY2_HALF, C_ASY2_QTR)).lo > 0, "Thm 1.3 C=2 failed")
    bins_f2_S, skip_f2_S, depth_f2_S, min_f2_margin = verify_finite_centered(
        C_ASY_LEAD_13, C_ASY2_HALF, C_ASY2_QTR, R_cut3_q, R_MIN_L, pS, "Thm 1.3 Pkg S' [2.25, 9]")
    # R >= 9 is certified algebraically in Section 4.2 above!

    print(f"[Module 4] ALL THREE THEOREMS CERTIFIED ({monotonic()-t0:.2f}s):", flush=True)
    print(f"   Theorem 1.1 (ALL knots & links, Package S' alone on R >= 9/4):", flush=True)
    print(f"       Rop(K) >= {float(C_UNIF_ALL):.4f} C^(3/4)  [bins=1+{bins_unif_S} (d{max_depth_u}), min_ratio_S>={min_ratio_diag:.5f}]", flush=True)
    print(f"   Theorem 1.2 (Single-term explicit asymptotic, ALL knots & links):", flush=True)
    print(f"       Rop(K) >= {float(C_ASY_LEAD_12):.3f} C^(3/4) - {float(C_ASY_CORR):.3f} C^(1/2)  "
          f"[bins={bins_asy_S}+{bins_asy_L}, R>=16<={C_corr_R16_hi.upper_float():.5f}]", flush=True)
    print(f"   Theorem 1.3 (Explicit three-power bound, ALL knots & links):", flush=True)
    print(f"       Rop(K) >= {float(C_ASY_LEAD_13):.4f} C^(3/4) - {float(C_ASY2_HALF):.5f} C^(1/2) - {float(C_ASY2_QTR):.4f} C^(1/4)  "
          f"[C_asy_L>={C_asy_L_est:.6f}, c_half<={c2_half_diag:.6f}, c_qtr<={c2_qtr_diag:.5f}, bins_S={bins_f2_S}]", flush=True)

    return {
        "theorem_1_1_uniform_all_knots_and_links": str(C_UNIF_ALL),
        "theorem_1_1_min_ratio_on_S_lower": round(min_ratio_diag, 6),
        "theorem_1_2_asymptotic_lead": str(C_ASY_LEAD_12),
        "theorem_1_2_asymptotic_corr": str(C_ASY_CORR),
        "theorem_1_3_lead": str(C_ASY_LEAD_13),
        "theorem_1_3_half": str(C_ASY2_HALF),
        "theorem_1_3_qtr": str(C_ASY2_QTR),
        "short_radius_G_S_upper": short_G_hi.upper_float(),
        "C_asy_L_lower_bound": C_asy_L_est,
        "B_inf_L_upper": pL["B_inf"].upper_float(),
        "D_bdry_L_upper": pL["D_bdry"].upper_float(),
        "T_L_upper": pL["t"].upper_float(),
        "B_lin_L_R16_upper": B_lin_L.upper_float(),
        "C_corr_Rge16_upper": C_corr_R16_hi.upper_float(),
        "three_power_c_half_upper": c2_half_diag,
        "three_power_c_qtr_upper": c2_qtr_diag,
        "three_power_min_margin_S_lower": round(min_f2_margin, 6),
        "bins": {
            "thm1_1_pre_c3": 1,
            "thm1_1_S_all_R": bins_unif_S,
            "thm1_1_max_depth": max_depth_u,
            "thm1_2_S": bins_asy_S,
            "thm1_2_L": bins_asy_L,
            "thm1_3_S": bins_f2_S,
        },
    }


def main():
    ap = argparse.ArgumentParser(
        description="Exact 50-digit integer/rational verifier for 6.004 uniform, 6.140 - 0.526 C^(1/2), and 6.1410 - 0.05564 C^(1/2) - 2.9412 C^(1/4)."
    )
    ap.add_argument("--output", type=Path, default=None, help="Optional JSON certificate path.")
    args = ap.parse_args()

    t_start = monotonic()
    fm_res = certify_fary_milnor_self_tube((PKG_S["Ms"], PKG_L["Ms"]))
    sm_S = certify_sherman_morrison(PKG_S)
    sm_L = certify_sherman_morrison(PKG_L)
    res_S = certify_package(PKG_S)
    res_L = certify_package(PKG_L)
    thms = certify_theorems(fm_res, res_S, res_L)
    elapsed = monotonic() - t_start

    cert = {
        "status": "PASS",
        "scale_D": f"10^{len(str(D)) - 1}",
        "oscillatory_moment_scale_D_MOM": f"10^{len(str(D_MOM)) - 1}",
        "elapsed_seconds": round(elapsed, 2),
        "module1_fary_milnor_fenchel": {
            "straight_line_check_bounds": fm_res["straight_line_check_bounds"],
            "gpp_partA_lower": fm_res["gpp_partA_lower"],
            "gpp_partB_lower": fm_res["gpp_partB_lower"],
            "fm_raw_0_to_2_lower": fm_res["fm_raw_lower"],
            "delta_ext_2_to_pi_lower": fm_res["delta_ext_2_to_pi_lower"],
            "C_FM_Ms_8_lower": fm_res["c_fm"][PKG_S["Ms"]].lower_float(),
            "C_FM_Ms_7p6_lower": fm_res["c_fm"][PKG_L["Ms"]].lower_float(),
            "max_annihilation_frac_Ms_8_upper": fm_res["max_frac"][PKG_S["Ms"]],
            "max_annihilation_frac_Ms_7p6_upper": fm_res["max_frac"][PKG_L["Ms"]],
        },
        "module2_sherman_morrison": {"package_S_prime": sm_S, "package_L": sm_L},
        "module3_packages": {
            "package_S_prime": {
                "m00_interval": res_S["m00"].to_str(12),
                "m00_upper": res_S["m00"].upper_float(),
                "Delta1_lower": res_S["Delta1"].lower_float(),
                "Delta2_lower": res_S["Delta2"].lower_float(),
                "ex_ball_k2_upper": res_S["ex_ball_k2"].upper_float(),
                "n2_upper": res_S["n2"].upper_float(),
                "hess2_exact": res_S["hess2"].upper_float(),
                "bins_mon": res_S["bins_mon"],
                "min_Pmon_lower": res_S["min_Pmon_lower"],
                "bins_riesz": res_S["bins_riesz"],
                "max_depth_riesz": res_S["max_depth_riesz"],
                "min_riesz_inf_lower": res_S["min_riesz_inf_lower"],
                "min_riesz_Rmin_lower": res_S["min_riesz_Rmin_lower"],
            },
            "package_L": {
                "m00_interval": res_L["m00"].to_str(12),
                "m00_upper": res_L["m00"].upper_float(),
                "Delta1_lower": res_L["Delta1"].lower_float(),
                "Delta2_lower": res_L["Delta2"].lower_float(),
                "ex_planch_upper": res_L["ex_planch"].upper_float(),
                "n2_upper": res_L["n2"].upper_float(),
                "hess2_exact": res_L["hess2"].upper_float(),
                "bins_mon": res_L["bins_mon"],
                "min_Pmon_lower": res_L["min_Pmon_lower"],
                "bins_riesz": res_L["bins_riesz"],
                "max_depth_riesz": res_L["max_depth_riesz"],
                "min_riesz_inf_lower": res_L["min_riesz_inf_lower"],
            },
        },
        "module4_theorems": thms,
    }
    print(f"\nALL CHECKS PASSED in {elapsed:.2f}s (scale D = 10^{len(str(D)) - 1}).", flush=True)
    if args.output is not None:
        args.output.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote certificate to {args.output}", flush=True)


if __name__ == "__main__":
    main()
