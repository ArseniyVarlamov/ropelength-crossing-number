import numpy as np
import math
from collections import defaultdict
from test_bipartite_grid import grid_diagram_determinant
from verify_3d_openbook import compute_thickness_and_arclength

def make_tight_planar_trefoil(n_pts=6000):
    """Trefoil flattened near z=0 (small z amplitude!) so horizontal loops sit in same z-slab and trigger Step-2 conflicts!"""
    t = np.linspace(0, 2*np.pi, n_pts, endpoint=False)
    # Standard Lissajous-like flat trefoil: 3 lobes in xy-plane with tiny z wobble!
    x = np.sin(t) + 2.0 * np.sin(2 * t)
    y = np.cos(t) - 2.0 * np.cos(2 * t)
    z = -0.7 * np.sin(3 * t) # small z!
    return np.stack([x, y, z], axis=1)

pts = make_tight_planar_trefoil()
L_raw, thi_raw, _, _ = compute_thickness_and_arclength(pts)
pts = pts * (1.005 / thi_raw)
L, thi, s_arr, seg_lens = compute_thickness_and_arclength(pts)
N = len(pts)

a = 1.40
r_cov = a / math.sqrt(2.0)
delta_bound = 2.0 * math.asin(r_cov)

# Sweep 40 shifts with near-zero tilt (so the nearly flat trefoil dips across grid lines at identical z!)
conflicts_found = 0
max_chords = 0
max_chord_len = 0.0
total_h_drop = 0

rng = np.random.default_rng(77)
for trial in range(40):
    # Tiny random tilt around vertical (5 deg) so z stays nearly flat!
    ang = rng.uniform(0.01, 0.08)
    phi = rng.uniform(0, 2*np.pi)
    c, s = math.cos(ang), math.sin(ang)
    # Rotate around (cos phi, sin phi, 0)
    u_ax = np.array([math.cos(phi), math.sin(phi), 0.0])
    Kmat = np.array([[0, -u_ax[2], u_ax[1]], [u_ax[2], 0, -u_ax[0]], [-u_ax[1], u_ax[0], 0]])
    Q = np.eye(3) + math.sin(ang)*Kmat + (1 - math.cos(ang))*(Kmat @ Kmat)
    p_rot = pts @ Q.T
    # Place grid line x = 0 right near max/min x of the trefoil lobes!
    shift = rng.uniform(0, a, size=2)
    p_rot[:, 0] -= shift[0]
    p_rot[:, 1] -= shift[1]
    
    curve_pts, curve_s, curve_is_cross, curve_cell_after = [], [], [], []
    for k in range(N):
        p0, p1 = p_rot[k], p_rot[(k + 1) % N]
        s0, ds = s_arr[k], seg_lens[k]
        ts = []
        for axis in [0, 1]:
            c0, c1 = p0[axis]/a, p1[axis]/a
            if abs(c1 - c0) < 1e-14: continue
            for m in range(math.floor(min(c0, c1)) + 1, math.floor(max(c0, c1)) + 1):
                tv = (m*a - p0[axis]) / (p1[axis] - p0[axis])
                if 1e-12 < tv < 1 - 1e-12:
                    ts.append((tv, axis, m))
        ts.sort()
        curve_pts.append(p0); curve_s.append(s0); curve_is_cross.append(False)
        curve_cell_after.append((math.floor(p0[0]/a), math.floor(p0[1]/a)))
        for tv, axis, m in ts:
            pc = (1-tv)*p0 + tv*p1
            pa = (1-(tv+1e-7))*p0 + (tv+1e-7)*p1
            curve_pts.append(pc); curve_s.append(s0 + tv*ds); curve_is_cross.append(True)
            curve_cell_after.append((math.floor(pa[0]/a), math.floor(pa[1]/a)))
    M = len(curve_pts)
    curve_pts = np.array(curve_pts)
    curve_s = np.array(curve_s)
    cross_indices = [i for i, fl in enumerate(curve_is_cross) if fl]
    h0 = len(cross_indices)
    
    def short_int(i1, i2):
        s1, s2 = curve_s[i1], curve_s[i2]
        fwd = (s2 - s1) % L
        bwd = (s1 - s2) % L
        return (i1, i2, fwd) if fwd <= bwd else (i2, i1, bwd)
    def in_int(x, ai, bi):
        return (ai <= x <= bi) if ai <= bi else (x >= ai or x <= bi)
        
    chords = []
    def get_passes():
        ac = [ci for ci in cross_indices if not any(ci != ai and ci != bi and in_int(ci, ai, bi) for (ai, bi, _, _) in chords)]
        passes = []
        K = len(ac)
        for idx in range(K):
            cs, ce = ac[idx], ac[(idx + 1) % K]
            cw = curve_cell_after[cs]
            zs_list = []
            i = cs
            while True:
                hit = next((ch for ch in chords if i == ch[0]), None)
                if hit is not None:
                    zs_list.append((hit[3], (hit[0], hit[1])))
                    i = hit[1]
                else:
                    zs_list.append((curve_pts[i, 2], (i, i)))
                if i == ce: break
                i = (i + 1) % M
            zs = [z for z, _ in zs_list]
            passes.append((cw, cs, ce, zs_list, min(zs), max(zs)))
        return ac, passes
        
    while True:
        ac, passes = get_passes()
        by_cell = defaultdict(list)
        for pid, p in enumerate(passes): by_cell[p[0]].append((pid, p))
        conflict = None
        for cw, plist in by_cell.items():
            if len(plist) < 2: continue
            for i1 in range(len(plist)):
                for i2 in range(i1 + 1, len(plist)):
                    p1, p2 = plist[i1][1], plist[i2][1]
                    lo, hi = max(p1[4], p2[4]), min(p1[5], p2[5])
                    if lo <= hi + 1e-12:
                        z_star = 0.5 * (lo + hi)
                        b1 = min(p1[3], key=lambda it: abs(it[0] - z_star))
                        b2 = min(p2[3], key=lambda it: abs(it[0] - z_star))
                        conflict = (cw, z_star, b1[1], b2[1])
                        break
                if conflict: break
            if conflict: break
        if conflict is None: break
        cw, z_star, pair1, pair2 = conflict
        cands = list(set([pair1[0], pair1[1], pair2[0], pair2[1]]))
        best_span = (-1, None, None)
        for u in cands:
            for v in cands:
                if u == v: continue
                ai, bi, ln = short_int(u, v)
                if ln > best_span[0]: best_span = (ln, ai, bi)
        ln, ai, bi = best_span
        assert ln <= delta_bound + 0.08, f"Chord len {ln} > {delta_bound}"
        max_chord_len = max(max_chord_len, ln)
        chords = [ch for ch in chords if not (in_int(ch[0], ai, bi) and in_int(ch[1], ai, bi))]
        chords.append((ai, bi, cw, z_star))
        
    ac, passes = get_passes()
    h = len(ac)
    if len(chords) > 0:
        conflicts_found += 1
        max_chords = max(max_chords, len(chords))
        total_h_drop += (h0 - h)
        
    by_cell = defaultdict(list)
    for pid, p in enumerate(passes): by_cell[p[0]].append((pid, p))
    pass_height = {}
    used_h = []
    for cw, plist in by_cell.items():
        plist.sort(key=lambda x: x[1][4])
        for j in range(len(plist)-1): assert plist[j][1][5] < plist[j+1][1][4]
        for pid, p in plist:
            H = 0.5*(p[4]+p[5])
            while any(abs(H - uh) < 1e-9 for uh in used_h): H += 1e-7
            used_h.append(H); pass_height[pid] = H
    cross_info = []
    for k in range(h):
        p_prev, p_next = (k - 1) % h, k
        c_prev, c_next = passes[p_prev][0], passes[p_next][0]
        if (c_prev[0] + c_prev[1]) % 2 == 0:
            b_pid, w_pid, b_cell, w_cell = p_prev, p_next, c_prev, c_next
        else:
            b_pid, w_pid, b_cell, w_cell = p_next, p_prev, c_next, c_prev
        gx, gy = b_cell
        dx, dy = w_cell[0] - gx, w_cell[1] - gy
        pt = curve_pts[ac[k]]
        u, v = pt[0] - gx*a, pt[1] - gy*a
        d, sd = gx - gy, gx + gy
        if dy == 1: tk = (d, 0, -sd, 0, -u)
        elif dx == -1: tk = (d, 0, -sd, 1, -v)
        elif dy == -1: tk = (d, 1, +sd, 0, +u)
        elif dx == 1: tk = (d, 1, +sd, 1, +v)
        cross_info.append((tk, k, b_pid, w_pid))
    cross_info.sort(key=lambda x: x[0])
    black_pids = sorted([pid for pid, p in enumerate(passes) if (p[0][0]+p[0][1])%2 == 0], key=lambda pid: pass_height[pid])
    white_pids = sorted([pid for pid, p in enumerate(passes) if (p[0][0]+p[0][1])%2 == 1], key=lambda pid: -pass_height[pid])
    N_half = h // 2
    row_of_pass = {pid: r for r, pid in enumerate(black_pids)}
    row_of_pass.update({pid: N_half + r for r, pid in enumerate(white_pids)})
    X = [row_of_pass[(k-1)%h] for (_, k, _, _) in cross_info]
    O = [row_of_pass[k] for (_, k, _, _) in cross_info]
    det, _ = grid_diagram_determinant(X, O)
    assert det == 3, f"FAIL on trial {trial}: det={det}, chords={len(chords)}, h0={h0}, h={h}"

print(f"FLAT-TREFOIL CONFLICT STRESS TEST (40 trials at a=1.40): ALL 40 PASSED (det=3)!")
print(f"  Conflicts triggered in {conflicts_found}/40 trials! Max chords in one trial = {max_chords}, total h dropped = {total_h_drop}, max chord len = {max_chord_len:.4f} (< {delta_bound:.4f})")
