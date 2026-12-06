#!/usr/bin/env python3
"""
Standalone exact integer/rational verifier for finite 3D closed-braid knots
proving an unconditional smooth C^{1,1} upper bound for constant 22a:
    C_22a = inf_K Rop(K) / C(K)^{3/4} <= B

Uses ONLY the Python standard library. ALL proof decisions use exact arbitrary-precision
integer arithmetic and outward-rounded integer intervals (zero floating-point proof decisions,
explicit require() checks never bypassed by `python3 -O`).

What it certifies from the coordinate file alone:
  Module 1 (Topology): Strict closed n-braid (X_i Y_{i+1} - Y_i X_{i+1} > 0 on every edge),
            exact integer braid index n, general-position xy-projection (no collinear overlap,
            no vertex-on-edge contact, no triple point), exact signed crossing writhe wr(beta),
            and exact Slice-Bennequin + Seifert lower bound C(K) >= |wr(beta)| - n + 2.
  Module 2 (Smooth C^{1,1} Geometry): Explicit inscribed-circular-arc C^{1,1} curve gamma
            with certified length upper bound L(gamma) <= L(P) <= L_up, certified curvature
            radius R_i >= r_0 at every vertex, exact Hausdorff corner-shift bounds delta_i,
            and exact smooth arc-length lower bounds.
  Module 3 (Global Thickness & Isotopy): Exhaustive 3D integer spatial-grid verification that
            every pair of smooth pieces (gamma_i, gamma_j) is EITHER strictly non-doubly-critical
            (via certified positive tangent-projection integral <gamma(s2)-gamma(s1), T(s1)> > 0)
            OR separated by an exact integer separating-plane certificate
                d(e_i, e_j) - delta_edge(i) - delta_edge(j) >= 2 * r_0.
            By Litherland-Simon-Durumeric-Rawdon (1999) / Cantarella-Kusner-Sullivan (2002),
            tau(gamma) >= r_0. Also verifies straight-line homotopy isotopy gamma ~ P preserving
            strict braid monotonicity and disjointness, hence C(gamma) = C(P) >= C_SB.
  Module 4 (Final Rational Bound): Certifies L_up^4 < B^4 * r_0^4 * C_SB^3 in exact integers.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from decimal import Decimal, ROUND_HALF_EVEN
from fractions import Fraction
import json
import math
from pathlib import Path
import time


COORD_SCALE = 10 ** 9   # Exact decimal coordinate scale: 10^(-9)
IV_SCALE = 10 ** 18     # Outward-rounded interval scale: 10^(-18)

# Exact pi bounds at scale 10^18:
# pi = 3.1415926535897932384626...
PI_LO = 3141592653589793238
PI_HI = 3141592653589793239
PI_HALF_LO = PI_LO // 2


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def ceil_div(a: int, b: int) -> int:
    require(b > 0, "ceil_div non-positive denominator")
    return -((-a) // b)


def isqrt_floor(n: int) -> int:
    require(n >= 0, "isqrt_floor negative")
    return math.isqrt(n)


def isqrt_ceil(n: int) -> int:
    require(n >= 0, "isqrt_ceil negative")
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def parse_decimal_to_int(tok: str, scale_digits: int = 9) -> int:
    """Exact string-to-scaled-integer decimal parser via stdlib Decimal (zero binary floats!)."""
    d = Decimal(tok.strip())
    require(d.is_finite(), f"non-finite coordinate: {tok}")
    scaled = (d * (Decimal(10) ** scale_digits)).to_integral_value(rounding=ROUND_HALF_EVEN)
    return int(scaled)


def load_exact_polygon(path: Path) -> list[tuple[int, int, int]]:
    pts: list[tuple[int, int, int]] = []
    with path.open("r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            require(len(parts) == 3, f"expected 3 coordinates per line, got: {line}")
            pts.append((
                parse_decimal_to_int(parts[0]),
                parse_decimal_to_int(parts[1]),
                parse_decimal_to_int(parts[2]),
            ))
    require(len(pts) >= 6, "polygon too small")
    return pts


def verify_module1_braid_and_writhe(V: list[tuple[int, int, int]]) -> dict:
    N = len(V)
    braid_index = 0
    min_cxy = None
    min_r2 = None

    xs = [p[0] for p in V]
    ys = [p[1] for p in V]
    zs = [p[2] for p in V]

    for i in range(N):
        i1 = (i + 1) % N
        xi, yi = xs[i], ys[i]
        xj, yj = xs[i1], ys[i1]
        r2 = xi * xi + yi * yi
        require(r2 > 0, f"vertex {i} hits z-axis")
        if min_r2 is None or r2 < min_r2:
            min_r2 = r2
        cxy = xi * yj - yi * xj
        require(cxy > 0, f"edge {i} fails strict braid monotonicity (cxy={cxy})")
        if min_cxy is None or cxy < min_cxy:
            min_cxy = cxy
        # Exact crossing of positive x-axis {y=0, x>0}:
        if yi <= 0 and yj > 0:
            braid_index += 1

    require(braid_index >= 2, f"braid index {braid_index} < 2")

    # Build sound 2D integer spatial grid over exact integer bounding boxes
    max_span = 1
    for i in range(N):
        i1 = (i + 1) % N
        max_span = max(max_span, abs(xs[i1] - xs[i]), abs(ys[i1] - ys[i]))
    cell = max(max_span * 2, (max(xs) - min(xs)) // 120, 1)

    grid: dict[tuple[int, int], list[int]] = defaultdict(list)
    ebbox = []
    for i in range(N):
        i1 = (i + 1) % N
        x0, x1 = (xs[i], xs[i1]) if xs[i] <= xs[i1] else (xs[i1], xs[i])
        y0, y1 = (ys[i], ys[i1]) if ys[i] <= ys[i1] else (ys[i1], ys[i])
        ebbox.append((x0, x1, y0, y1))
        for gx in range(x0 // cell, x1 // cell + 1):
            for gy in range(y0 // cell, y1 // cell + 1):
                grid[(gx, gy)].append(i)

    writhe = 0
    pos_cross = 0
    neg_cross = 0
    crossing_pts: set[tuple[Fraction, Fraction]] = set()
    checked_pairs: set[tuple[int, int]] = set()

    for cell_edges in grid.values():
        m = len(cell_edges)
        for a_idx in range(m):
            i = cell_edges[a_idx]
            ax0, ax1, ay0, ay1 = ebbox[i]
            for b_idx in range(a_idx + 1, m):
                j = cell_edges[b_idx]
                if i > j:
                    ii, jj = j, i
                else:
                    ii, jj = i, j
                diff = jj - ii
                if diff <= 1 or diff >= N - 1:
                    continue
                bx0, bx1, by0, by1 = ebbox[jj]
                if ax1 < bx0 or bx1 < ax0 or ay1 < by0 or by1 < ay0:
                    continue
                pair = (ii, jj)
                if pair in checked_pairs:
                    continue
                checked_pairs.add(pair)

                i1 = (ii + 1) % N
                j1 = (jj + 1) % N
                ax, ay, az = xs[ii], ys[ii], zs[ii]
                dx1, dy1, dz1 = xs[i1] - ax, ys[i1] - ay, zs[i1] - az
                cx, cy, cz = xs[jj], ys[jj], zs[jj]
                dx2, dy2, dz2 = xs[j1] - cx, ys[j1] - cy, zs[j1] - cz

                det = dx1 * dy2 - dy1 * dx2
                rx, ry = cx - ax, cy - ay
                if det == 0:
                    # Collinear check: must not overlap in 2D!
                    cross_col = rx * dy1 - ry * dx1
                    if cross_col == 0:
                        # On same line: require projections strictly disjoint!
                        if abs(dx1) >= abs(dy1):
                            require(max(ax, xs[i1]) < min(cx, xs[j1]) or max(cx, xs[j1]) < min(ax, xs[i1]),
                                    f"collinear overlapping edges {ii}, {jj}")
                        else:
                            require(max(ay, ys[i1]) < min(cy, ys[j1]) or max(cy, ys[j1]) < min(ay, ys[j1]),
                                    f"collinear overlapping edges {ii}, {jj}")
                    continue

                ns = rx * dy2 - ry * dx2
                nt = rx * dy1 - ry * dx1
                if det > 0:
                    in_s_closed = (0 <= ns <= det)
                    in_t_closed = (0 <= nt <= det)
                    in_s_open = (0 < ns < det)
                    in_t_open = (0 < nt < det)
                else:
                    in_s_closed = (det <= ns <= 0)
                    in_t_closed = (det <= nt <= 0)
                    in_s_open = (det < ns < 0)
                    in_t_open = (det < nt < 0)

                if not (in_s_closed and in_t_closed):
                    continue
                # General position: forbid vertex-on-edge contact!
                require(in_s_open and in_t_open,
                        f"degenerate endpoint crossing between edges {ii} and {jj}")

                # Exact crossing coordinates (check no triple points!)
                xc = Fraction(ax * det + ns * dx1, det)
                yc = Fraction(ay * det + ns * dy1, det)
                pt = (xc, yc)
                require(pt not in crossing_pts, f"triple point in xy projection at {pt}")
                crossing_pts.add(pt)

                # Exact z_diff * det = det*(z_i - z_j) + ns*dz1 - nt*dz2
                z_diff_det = det * (az - cz) + ns * dz1 - nt * dz2
                require(z_diff_det != 0, f"self-intersection between edges {ii} and {jj}")
                if z_diff_det > 0:
                    writhe += 1
                    pos_cross += 1
                else:
                    writhe -= 1
                    neg_cross += 1

    abs_wr = abs(writhe)
    require(abs_wr - braid_index >= 1,
            f"Slice-Bennequin nontriviality failed: |wr|={abs_wr}, n={braid_index}")
    c_sb = abs_wr - braid_index + 2

    return {
        "vertices": N,
        "braid_index": braid_index,
        "total_xy_crossings": pos_cross + neg_cross,
        "positive_crossings": pos_cross,
        "negative_crossings": neg_cross,
        "writhe": writhe,
        "certified_crossing_number_lower": c_sb,
        "min_r_squared_scaled": min_r2,
        "min_edge_cxy_scaled": min_cxy,
    }


def cos_lower_iv(th_hi_iv: int) -> int:
    """
    Rigorous lower bound for cos(theta) on [0, pi] given upper bound theta <= th_hi_iv / IV_SCALE,
    using alternating Taylor lower bound:
      cos(x) >= 1 - x^2/2 + x^4/24 - x^6/720  for ALL real x!
    Since cos is decreasing on [0, pi], cos(theta) >= cos(th_hi) >= Taylor6(th_hi)!
    """
    require(0 <= th_hi_iv <= PI_HI, "cos_lower_iv out of [0, pi]")
    x = th_hi_iv
    D = IV_SCALE
    # Upper bound on x^2:
    x2_hi = ceil_div(x * x, D)
    # Lower bound on x^2:
    x2_lo = (x * x) // D
    # Lower bound on x^4:
    x4_lo = (x2_lo * x2_lo) // D
    # Upper bound on x^6:
    x4_hi = ceil_div(x2_hi * x2_hi, D)
    x6_hi = ceil_div(x4_hi * x2_hi, D)
    # 1 - x2_hi/2 + x4_lo/24 - x6_hi/720 (rounded DOWN!)
    term2 = ceil_div(x2_hi, 2)
    term4 = x4_lo // 24
    term6 = ceil_div(x6_hi, 720)
    res = D - term2 + term4 - term6
    return max(-D, res)


def verify_module2_and_3_smooth_thickness(
    V: list[tuple[int, int, int]],
    r0_frac: Fraction | None = None,
) -> dict:
    """
    Verify inscribed-arc smooth C^{1,1} curve geometry, curvature, exact separating-plane
    global thickness, and ambient isotopy with polygon P.
    """
    N = len(V)
    S = COORD_SCALE
    D = IV_SCALE
    # D / S = 10^9
    DS = D // S

    # 1. Exact edge vectors and length intervals [l_lo, l_hi] at scale D
    dx = [0] * N
    dy = [0] * N
    dz = [0] * N
    l_lo = [0] * N
    l_hi = [0] * N
    L_poly_hi = 0
    max_l_hi = 0
    min_l_lo = 10 ** 30

    for i in range(N):
        i1 = (i + 1) % N
        ex = V[i1][0] - V[i][0]
        ey = V[i1][1] - V[i][1]
        ez = V[i1][2] - V[i][2]
        dx[i], dy[i], dz[i] = ex, ey, ez
        l2 = ex * ex + ey * ey + ez * ez
        require(l2 > 0, f"zero-length edge {i}")
        # l_true = sqrt(l2) / S, so l_true * D = sqrt(l2 * DS^2)
        l2_scaled = l2 * DS * DS
        lo = isqrt_floor(l2_scaled)
        hi = isqrt_ceil(l2_scaled)
        l_lo[i] = lo
        l_hi[i] = hi
        L_poly_hi += hi
        if hi > max_l_hi:
            max_l_hi = hi
        if lo < min_l_lo:
            min_l_lo = lo

    # 2. Exact inscribed circular arc radii R_i >= R_lo[i], turning angles theta_i <= th_hi[i],
    #    corner Hausdorff shift delta_i <= delta_hi[i], and smooth arc-length lower bounds!
    R_lo = [0] * N
    th_hi = [0] * N
    delta_hi = [0] * N
    dL_hi = [0] * N
    min_R_lo = 10 ** 30
    max_delta_hi = 0

    for i in range(N):
        im = (i - 1) % N
        u_dot_v = dx[im] * dx[i] + dy[im] * dy[i] + dz[im] * dz[i]
        require(u_dot_v > 0, f"vertex {i} turning angle >= pi/2 (dot={u_dot_v})")

        # Exact integer cross product squared: |u x v|^2 = |u|^2 |v|^2 - (u.v)^2
        cx = dy[im] * dz[i] - dz[im] * dy[i]
        cy = dz[im] * dx[i] - dx[im] * dz[i]
        cz = dx[im] * dy[i] - dy[im] * dx[i]
        c2 = cx * cx + cy * cy + cz * cz

        # Tangent leg length t_i = 0.5 * min(l_{im}, l_i):
        t_lo = min(l_lo[im], l_lo[i]) // 2
        t_hi = ceil_div(min(l_hi[im], l_hi[i]), 2)

        if c2 == 0:
            R_lo[i] = 10 ** 25
            th_hi[i] = 0
            delta_hi[i] = 0
            dL_hi[i] = 0
            continue

        # tan(theta_i / 2) = |u x v| / (|u||v| + u.v)!!
        # CHECK EXACT IDENTITY:
        #   sin(th) / (1 + cos(th)) = tan(th/2)!
        #   Multiply num & den by |u||v|:  |u x v| / (|u||v| + u.v) = tan(th/2)!!
        # OH HOW CLEAN!! NO CANCELLATION AT SMALL ANGLES!!
        # At scale S^2: |u||v| in [ab_lo, ab_hi] where:
        ab_lo = (l_lo[im] * l_lo[i]) // (DS * DS)  # lower bound on |u||v| in S^2 units
        ab_hi = ceil_div(l_hi[im] * l_hi[i], DS * DS)
        den_lo = ab_lo + u_dot_v
        den_hi = ab_hi + u_dot_v
        require(den_lo > 0, "degenerate denominator in tan(th/2)")

        # tan_half in [tan_lo, tan_hi] at scale D:
        num_hi = isqrt_ceil(c2 * D * D)
        num_lo = isqrt_floor(c2 * D * D)
        tan_hi = ceil_div(num_hi, den_lo)
        require(tan_hi < D, f"vertex {i} has tan(th/2) >= 1")

        # R_i = t_i / tan(th/2) >= t_lo * D / tan_hi (at scale D):
        r_lo_i = (t_lo * D) // tan_hi
        R_lo[i] = r_lo_i
        if r_lo_i < min_R_lo:
            min_R_lo = r_lo_i

        # Turning angle upper bound: theta_i = 2 * atan(tan_half) <= 2 * tan_half
        th_hi[i] = 2 * tan_hi

        # Hausdorff shift upper bound: delta_i < t_i^2 / (2 * R_i) <= t_hi^2 / (2 * r_lo_i)
        # Wait: even simpler exact formula: delta_i = t_i * tan(th/2) / (1 + sqrt(1 + tan^2)) < t_i * tan(th/2) / 2!
        # CHECK: t_i * tan(th/2) / 2 == t_i^2 / (2 * R_i)!
        del_i = ceil_div(t_hi * tan_hi, 2 * D)
        delta_hi[i] = del_i
        if del_i > max_delta_hi:
            max_delta_hi = del_i

        # Smooth arc-length reduction upper bound: dL_i = 2 t_i - R_i theta_i <= (2/3) * t_i * tan(th/2)^2!
        tan2_hi = ceil_div(tan_hi * tan_hi, D)
        dL_hi[i] = ceil_div(2 * t_hi * tan2_hi, 3 * D)

    # Edge-level Hausdorff shift & smooth arc-length lower bound:
    delta_edge = [max(delta_hi[i], delta_hi[(i + 1) % N]) for i in range(N)]
    l_smooth_lo = [
        l_lo[i] - ceil_div(dL_hi[i], 2) - ceil_div(dL_hi[(i + 1) % N], 2)
        for i in range(N)
    ]
    for i in range(N):
        require(l_smooth_lo[i] > 0, f"edge {i} smooth length lower bound <= 0")

    # Prefix sums for O(1) arc turning-angle and length queries
    pref_th = [0] * (N + 1)
    pref_lhi = [0] * (N + 1)
    for i in range(N):
        pref_th[i + 1] = pref_th[i] + th_hi[i]
        pref_lhi[i + 1] = pref_lhi[i] + l_hi[i]

    def shorter_arc_order(i: int, j: int) -> tuple[int, int, int]:
        """Return (start_edge, end_edge, count_edges) for the shorter arc between i and j."""
        d_fwd = (j - i) % N
        d_bwd = N - d_fwd
        if d_fwd <= d_bwd:
            return i, j, d_fwd
        return j, i, d_bwd

    def arc_theta_upper(a: int, b: int) -> int:
        """Upper bound on sum of th_hi[k] for all vertices k on arc from edge a through edge b (v_a .. v_{b+1})."""
        # Vertices touched by edges a, a+1, ..., b are v_a, v_{a+1}, ..., v_{b+1} (inclusive).
        cnt_v = ((b - a) % N) + 2
        if a + cnt_v <= N:
            return pref_th[a + cnt_v] - pref_th[a]
        return (pref_th[N] - pref_th[a]) + pref_th[(a + cnt_v) - N]

    def is_certified_local_non_critical(i: int, j: int) -> bool:
        """
        Certify that for ALL s1 in gamma_i and s2 in gamma_j,
            <gamma(s2) - gamma(s1), T(s1)> > 0
        so (gamma_i, gamma_j) CANNOT contain any doubly critical pair!
        """
        a, b, span = shorter_arc_order(i, j)
        th_tot = arc_theta_upper(a, b)
        if th_tot < PI_HALF_LO:
            return True
        if th_tot >= PI_LO:
            return False
        # Exact integral lower bound:
        # Every point s in gamma_k (for k = a+1 .. b-1) has angle(T(s), T(s1)) <= th_cum(a..k+1).
        # Start piece gamma_a has th <= th_hi[a] + th_hi[a+1] < pi/2 -> contribution >= 0!
        # End piece gamma_b has worst-case angle th_tot -> contribution >= l_hi[b] * min(0, cos_lower(th_tot)).
        th_start = th_hi[a] + th_hi[(a + 1) % N]
        if th_start >= PI_HALF_LO:
            return False
        integral_lo = 0  # scale D^2
        th_cum = th_start
        for step in range(1, span):
            k = (a + step) % N
            th_cum += th_hi[(k + 1) % N]
            if th_cum >= PI_LO:
                return False
            c_lo = cos_lower_iv(th_cum)
            if c_lo >= 0:
                integral_lo += l_smooth_lo[k] * c_lo
            else:
                integral_lo += l_hi[k] * c_lo
        c_end = cos_lower_iv(th_tot)
        if c_end < 0:
            integral_lo += l_hi[b] * c_end
        return integral_lo > 0

    # Helper: compute float hint normal for separating plane between segments e_i, e_j
    def separating_normal_hint(i: int, j: int) -> tuple[int, int, int]:
        i1 = (i + 1) % N
        j1 = (j + 1) % N
        ax, ay, az = float(V[i][0]), float(V[i][1]), float(V[i][2])
        d1x, d1y, d1z = float(dx[i]), float(dy[i]), float(dz[i])
        cx, cy, cz = float(V[j][0]), float(V[j][1]), float(V[j][2])
        d2x, d2y, d2z = float(dx[j]), float(dy[j]), float(dz[j])
        rx, ry, rz = ax - cx, ay - cy, az - cz
        a = d1x * d1x + d1y * d1y + d1z * d1z
        e = d2x * d2x + d2y * d2y + d2z * d2z
        f = d2x * rx + d2y * ry + d2z * rz
        c = d1x * rx + d1y * ry + d1z * rz
        b = d1x * d2x + d1y * d2y + d1z * d2z
        denom = a * e - b * b
        s = max(0.0, min(1.0, (b * f - c * e) / denom)) if denom > 1e-12 else 0.0
        t = (b * s + f) / e if e > 1e-12 else 0.0
        if t < 0.0:
            t = 0.0
            s = max(0.0, min(1.0, -c / a)) if a > 1e-12 else 0.0
        elif t > 1.0:
            t = 1.0
            s = max(0.0, min(1.0, (b - c) / a)) if a > 1e-12 else 0.0
        wx = (ax + s * d1x) - (cx + t * d2x)
        wy = (ay + s * d1y) - (cy + t * d2y)
        wz = (az + s * d1z) - (cz + t * d2z)
        wn = math.sqrt(wx * wx + wy * wy + wz * wz)
        if wn == 0.0:
            return (1, 0, 0)
        sc = 10 ** 7 / wn
        return (int(round(wx * sc)), int(round(wy * sc)), int(round(wz * sc)))

    def certify_pair_sep_lower(i: int, j: int) -> int:
        """
        Return a 100% rigorous exact integer LOWER BOUND (at scale D) on d(e_i, e_j)
        using a separating-plane certificate (pure exact integer Cauchy-Schwarz!).
        """
        nx, ny, nz = separating_normal_hint(i, j)
        n2 = nx * nx + ny * ny + nz * nz
        if n2 == 0:
            return 0
        i1 = (i + 1) % N
        j1 = (j + 1) % N
        p1 = nx * V[i][0] + ny * V[i][1] + nz * V[i][2]
        p2 = nx * V[i1][0] + ny * V[i1][1] + nz * V[i1][2]
        q1 = nx * V[j][0] + ny * V[j][1] + nz * V[j][2]
        q2 = nx * V[j1][0] + ny * V[j1][1] + nz * V[j1][2]
        m1 = p1 if p1 < p2 else p2
        m2 = q1 if q1 > q2 else q2
        g = m1 - m2
        if g <= 0:
            return 0
        # Exact lower bound on d = g / (S * sqrt(n2)) at scale D = DS * S:
        # d_iv = floor(g * DS / sqrt(n2)) = isqrt_floor((g * DS)^2 // n2)!
        return isqrt_floor((g * DS) * (g * DS) // n2)

    # First determine conservative search radius and sound 3D integer spatial hash grid!
    # Search threshold: we want to check every pair with d(e_i, e_j) <= 2*r_cap + 2*max_delta_hi!
    # Set r_cap = min(min_R_lo, 1.05 * D) (in D units) if r0_frac is None, else r0_frac * D!
    if r0_frac is not None:
        r0_iv = ceil_div(r0_frac.numerator * D, r0_frac.denominator)
        require(min_R_lo >= r0_iv, f"min curvature radius {min_R_lo/D:.6f} < r0 {float(r0_frac):.6f}")
        search_d_iv = 2 * r0_iv + 2 * max_delta_hi + (D // 100)  # +0.01 margin
    else:
        search_d_iv = min(2 * min_R_lo, 22 * (D // 10)) + 2 * max_delta_hi

    # Sound integer cell size in coordinate scale S:
    # Two edges with d(e_i, e_j) <= search_d have midpoint distance <= search_d + max_l_hi!
    # So cell_S = ceil((search_d_iv + max_l_hi) / DS) + 2 guarantees 3x3x3 stencil is 100% EXHAUSTIVE!
    cell_S = ceil_div(search_d_iv + max_l_hi, DS) + 2

    # Insert all edges by exact integer midpoint floor( (V[i]+V[i1]) // (2 * cell_S) )
    two_cell = 2 * cell_S
    grid3: dict[tuple[int, int, int], list[int]] = defaultdict(list)
    mids = [(0, 0, 0)] * N
    cells = [(0, 0, 0)] * N
    for i in range(N):
        i1 = (i + 1) % N
        mx2 = V[i][0] + V[i1][0]
        my2 = V[i][1] + V[i1][1]
        mz2 = V[i][2] + V[i1][2]
        mids[i] = (mx2, my2, mz2)
        c = (mx2 // two_cell, my2 // two_cell, mz2 // two_cell)
        cells[i] = c
        grid3[c].append(i)

    # Exact integer squared midpoint bound for quick rejection:
    # If |m_i - m_j| > search_d + 0.5*(l_i + l_j), then d(e_i, e_j) > search_d!
    # Note mids stores 2*m_i in S units, so |2*m_i - 2*m_j| > 2*search_d_S + l_i_S + l_j_S!
    search_d_S = ceil_div(search_d_iv, DS)
    l_hi_S = [ceil_div(v, DS) for v in l_hi]

    min_eff_sep_iv = search_d_iv  # certified lower bound on d(gamma_i, gamma_j) over all non-local pairs
    n_nonlocal_checked = 0
    n_local_certified = 0

    for i in range(N):
        gx, gy, gz = cells[i]
        mxi, myi, mzi = mids[i]
        li_s = l_hi_S[i]
        for dgx in (-1, 0, 1):
            for dgy in (-1, 0, 1):
                for dgz in (-1, 0, 1):
                    bucket = grid3.get((gx + dgx, gy + dgy, gz + dgz))
                    if bucket is None:
                        continue
                    for j in bucket:
                        if j <= i:
                            continue
                        diff = j - i
                        if diff <= 1 or diff >= N - 1:
                            # Adjacent edges: trivially local (only 1 shared corner, th_hi < pi/2)!
                            n_local_certified += 1
                            continue

                        # Exact integer midpoint-sphere sound rejection!
                        dm2x = mxi - mids[j][0]
                        dm2y = myi - mids[j][1]
                        dm2z = mzi - mids[j][2]
                        r_lim = 2 * search_d_S + li_s + l_hi_S[j]
                        if dm2x * dm2x + dm2y * dm2y + dm2z * dm2z > r_lim * r_lim:
                            continue

                        if is_certified_local_non_critical(i, j):
                            n_local_certified += 1
                            continue

                        # Non-local pair: certify exact separating plane lower bound!
                        n_nonlocal_checked += 1
                        d_poly_lo = certify_pair_sep_lower(i, j)
                        d_smooth_lo = d_poly_lo - delta_edge[i] - delta_edge[j]
                        if d_smooth_lo < min_eff_sep_iv:
                            min_eff_sep_iv = d_smooth_lo

    tau_smooth_lo_iv = min(min_R_lo, min_eff_sep_iv // 2)
    require(tau_smooth_lo_iv > 0, "certified smooth thickness <= 0")
    if r0_frac is not None:
        r0_req_iv = ceil_div(r0_frac.numerator * D, r0_frac.denominator)
        require(tau_smooth_lo_iv >= r0_req_iv,
                f"certified smooth thickness {tau_smooth_lo_iv/D:.8f} < target {float(r0_frac):.8f}")

    # Isotopy certificate: verify max_delta_hi < tau_smooth_lo / 4
    # (every point of P lies strictly inside the embedded open radius-tau_smooth normal tube
    #  around gamma, so nearest-point retraction onto gamma is an ambient isotopy P ~ gamma!)
    require(4 * max_delta_hi < tau_smooth_lo_iv,
            f"isotopy margin failed: max_delta={max_delta_hi/D:.6f}, tau={tau_smooth_lo_iv/D:.6f}")

    return {
        "L_poly_upper_iv": L_poly_hi,
        "L_poly_upper_frac": Fraction(L_poly_hi, D),
        "min_edge_lower": min_l_lo / D,
        "max_edge_upper": max_l_hi / D,
        "min_inscribed_radius_lower_iv": min_R_lo,
        "min_inscribed_radius_lower": min_R_lo / D,
        "max_corner_shift_upper": max_delta_hi / D,
        "min_nonlocal_smooth_sep_lower_iv": min_eff_sep_iv,
        "min_nonlocal_smooth_sep_lower": min_eff_sep_iv / D,
        "certified_smooth_thickness_lower_iv": tau_smooth_lo_iv,
        "certified_smooth_thickness_lower": tau_smooth_lo_iv / D,
        "local_pairs_certified": n_local_certified,
        "nonlocal_pairs_certified": n_nonlocal_checked,
        "isotopy_tube_ratio_upper": (max_delta_hi / tau_smooth_lo_iv),
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Exact integer/rational verifier for finite 22a knot.")
    ap.add_argument("xyz_file", type=Path)
    ap.add_argument("--target", type=str, default=None, help="Optional target rational upper bound B (e.g. 9.25)")
    ap.add_argument("--output", type=Path, default=None, help="Optional JSON certificate path")
    args = ap.parse_args()

    t0 = time.perf_counter()
    V = load_exact_polygon(args.xyz_file)
    print(f"[0/4] Loaded {len(V)} exact integer vertices (scale 10^9) from {args.xyz_file}")

    t1 = time.perf_counter()
    m1 = verify_module1_braid_and_writhe(V)
    print(f"[1/4] Module 1 PASS ({time.perf_counter()-t1:.2f}s): strict closed {m1['braid_index']}-braid, "
          f"crossings={m1['total_xy_crossings']} (+{m1['positive_crossings']}/-{m1['negative_crossings']}), "
          f"wr={m1['writhe']} => C(K) >= {m1['certified_crossing_number_lower']}")

    t2 = time.perf_counter()
    m23 = verify_module2_and_3_smooth_thickness(V)
    print(f"[2-3/4] Modules 2-3 PASS ({time.perf_counter()-t2:.2f}s): "
          f"L(gamma) <= {float(m23['L_poly_upper_frac']):.6f}, "
          f"min_R >= {m23['min_inscribed_radius_lower']:.6f}, "
          f"max_delta <= {m23['max_corner_shift_upper']:.6f}, "
          f"min_smooth_sep >= {m23['min_nonlocal_smooth_sep_lower']:.6f}")
    print(f"        Certified smooth C^{{1,1}} thickness tau(gamma) >= {m23['certified_smooth_thickness_lower']:.8f} "
          f"({m23['nonlocal_pairs_certified']} non-local separating-plane certs, "
          f"{m23['local_pairs_certified']} local tangent-integral certs)")

    # Module 4: Exact 4th-power rational bound certification!
    L_up = m23["L_poly_upper_iv"]
    tau_lo = m23["certified_smooth_thickness_lower_iv"]
    c_sb = m1["certified_crossing_number_lower"]

    # Compute exact 4-decimal outward-rounded upper bound B_4dec:
    # We need L_up^4 < B^4 * tau_lo^4 * c_sb^3
    # Compute ratio_4 = (L_up / tau_lo)^4 / c_sb^3 in exact integer arithmetic:
    # Find smallest integer b_int such that (b_int / 10000)^4 * tau_lo^4 * c_sb^3 > L_up^4!
    lhs = L_up ** 4
    rhs_base = (tau_lo ** 4) * (c_sb ** 3)
    # Binary search b_int in [1, 1000000] (scale 10^4)
    lo_b, hi_b = 1, 1000000
    while lo_b < hi_b:
        mid = (lo_b + hi_b) // 2
        if (mid ** 4) * rhs_base > lhs * (10000 ** 4):
            hi_b = mid
        else:
            lo_b = mid + 1
    b_4dec = Fraction(lo_b, 10000)
    require((b_4dec.numerator ** 4) * rhs_base > lhs * (b_4dec.denominator ** 4),
            "exact 4-decimal bound check failed")

    # Also 6-decimal raw upper bound:
    lo_b6, hi_b6 = (lo_b - 1) * 100, lo_b * 100
    while lo_b6 < hi_b6:
        mid = (lo_b6 + hi_b6) // 2
        if (mid ** 4) * rhs_base > lhs * (1000000 ** 4):
            hi_b6 = mid
        else:
            lo_b6 = mid + 1
    b_6dec = Fraction(lo_b6, 1000000)

    if args.target is not None:
        targ = Fraction(args.target)
        require((targ.numerator ** 4) * rhs_base > lhs * (targ.denominator ** 4),
                f"target bound {args.target} NOT achieved (certified <= {float(b_6dec):.6f})")

    elapsed = time.perf_counter() - t0
    print(f"[4/4] Module 4 PASS: CERTIFIED SMOOTH C^{{1,1}} BOUND: "
          f"C_22a <= {b_4dec.numerator}/{b_4dec.denominator} = {float(b_4dec):.4f} "
          f"(6-dec enclosure <= {float(b_6dec):.6f})")
    print(f"\nALL CHECKS PASSED in {elapsed:.2f}s (ZERO floating-point proof decisions).")

    if args.output is not None:
        cert = {
            "status": "PASS",
            "elapsed_seconds": round(elapsed, 3),
            "arithmetic": {
                "coord_scale": f"10^9",
                "interval_scale": f"10^18",
                "floating_point_decisions": False,
                "stdlib_only": True,
            },
            "module1_topology": m1,
            "module2_3_geometry": {k: (str(v) if isinstance(v, Fraction) else v) for k, v in m23.items()},
            "module4_bound": {
                "certified_4dec_exact": f"{b_4dec.numerator}/{b_4dec.denominator}",
                "certified_4dec_decimal": f"{float(b_4dec):.4f}",
                "certified_6dec_exact": f"{b_6dec.numerator}/{b_6dec.denominator}",
                "certified_6dec_decimal": f"{float(b_6dec):.6f}",
            },
        }
        args.output.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        print(f"Certificate saved to {args.output}")


if __name__ == "__main__":
    main()
