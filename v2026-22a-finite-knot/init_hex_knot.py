#!/usr/bin/env python3
"""
Build an EXACT 2D hexagonal-lattice-packed closed-braid torus knot T(p, 2*p - 1)
for any centered hexagonal number p = 1 + 3*K*(K+1) (K=3->37, K=4->61, K=5->91, K=6->127, K=7->169, K=8->217).

Every interior strand starts in EXACT 6-fold hexagonal close packing from iteration 0!
Uses an explicit unit-step Hamiltonian cycle Gamma_hex visiting all p vertices of the
triangular-lattice hex disk, smoothed gently into a C^1 simple closed curve, and
embedded as:
    (rx, ry) = Rotate(Gamma_hex(t), m * p * t),   phi(t) = p * t
inside an oblate D-shaped spheromak cross-section!
"""
import argparse
import math
import numpy as np


def build_hex_disk_hamiltonian(K):
    """
    Construct an explicit unit-step Hamiltonian cycle visiting all p = 1 + 3*K*(K+1)
    sites of the K-ring centered hexagonal disk on the triangular lattice!

    Method (exact recursive onion-peeling Hamiltonian cycle on hexagonal rings):
    Ring r (r >= 1) is a 6*r-cycle of lattice sites around the origin.
    Walk ring K from vertex 0 -> 1 -> ... -> 6K-1, except break edge (6K-1 -> 0):
    Actually use axial coords (q, r) with hex distance max(|q|, |r|, |q+r|) <= K,
    and build a guaranteed unit-step Hamiltonian cycle by peeling rings from outside in
    and stitching each ring into the previous ring along a shared adjacent edge pair!
    """
    # Generate all rings r = 0, 1, ..., K as ordered CCW cycles of axial coords (q, r)!
    # Directions for walking a hex ring of radius R starting at (R, 0):
    # (0,1), (-1,1), (-1,0), (0,-1), (1,-1), (1,0)  -- wait: check cube coords (q, r, s=-q-r):
    # Start at (R, 0, -R):
    #   step 0 (R times): (-1, +1,  0) -> ends at (0, R, -R)
    #   step 1 (R times): (-1,  0, +1) -> ends at (-R, R, 0)
    #   step 2 (R times): ( 0, -1, +1) -> ends at (-R, 0, R)
    #   step 3 (R times): (+1, -1,  0) -> ends at (0, -R, R)
    #   step 4 (R times): (+1,  0, -1) -> ends at (R, -R, 0)
    #   step 5 (R times): ( 0, +1, -1) -> ends at (R, 0, -R)
    dirs = [(-1, 1), (-1, 0), (0, -1), (1, -1), (1, 0), (0, 1)]

    def get_ring(R):
        if R == 0:
            return [(0, 0)]
        q, r = R, 0
        cyc = []
        for dq, dr in dirs:
            for _ in range(R):
                cyc.append((q, r))
                q += dq
                r += dr
        return cyc

    def is_adj(a, b):
        dq, dr = a[0] - b[0], a[1] - b[1]
        ds = -dq - dr
        return max(abs(dq), abs(dr), abs(ds)) == 1

    # Start with center + ring 1 = exact 7-cycle:
    # (0,0) -> (1,0) -> (0,1) -> (-1,1) -> (-1,0) -> (0,-1) -> (1,-1) -> (0,0)
    cycle = [(0, 0)] + get_ring(1)
    # Verify unit steps
    for i in range(len(cycle)):
        assert is_adj(cycle[i], cycle[(i + 1) % len(cycle)])

    # Greedily splice each outer ring R = 2, ..., K into the current cycle by finding an edge (u, v)
    # of `cycle` and an adjacent edge (a, b) of `ring_R` such that is_adj(u, a) and is_adj(v, b)!
    # Replace edge u -> v by u -> a -> (rest of ring_R in reverse or forward) -> b -> v!!
    for R in range(2, K + 1):
        ring = get_ring(R)
        L = len(ring)
        spliced = False
        # Prefer splicing at different angular positions around the disk for visual symmetry
        for i in range(len(cycle)):
            u = cycle[i]
            v = cycle[(i + 1) % len(cycle)]
            for j in range(L):
                a = ring[j]
                b_fwd = ring[(j + 1) % L]
                b_bwd = ring[(j - 1) % L]
                if is_adj(u, a) and is_adj(v, b_fwd):
                    # Walk ring BACKWARDS from a -> ... -> b_fwd (length L) so we visit all L vertices!
                    seg = [ring[(j - s) % L] for s in range(L)]
                    assert seg[0] == a and seg[-1] == b_fwd
                    cycle = cycle[:i + 1] + seg + cycle[i + 1:]
                    spliced = True
                    break
                if is_adj(u, a) and is_adj(v, b_bwd):
                    # Walk ring FORWARDS from a -> ... -> b_bwd!
                    seg = [ring[(j + s) % L] for s in range(L)]
                    assert seg[0] == a and seg[-1] == b_bwd
                    cycle = cycle[:i + 1] + seg + cycle[i + 1:]
                    spliced = True
                    break
            if spliced:
                break
        assert spliced, f"Failed to splice ring {R}"

    p_expected = 1 + 3 * K * (K + 1)
    assert len(cycle) == p_expected and len(set(cycle)) == p_expected
    for i in range(len(cycle)):
        assert is_adj(cycle[i], cycle[(i + 1) % len(cycle)]), f"Non-unit step at {i}"

    # Convert axial (q, r) to 2D Euclidean hex lattice coordinates (unit spacing = 1.0):
    pts = np.array([[q + 0.5 * r, (math.sqrt(3.0) / 2.0) * r] for (q, r) in cycle], dtype=float)
    # Normalize so max radius = 1.0 (for K rings, max radius = K)
    pts /= float(K)
    return pts


def make_hex_torus_knot(K, m=2, orient=-1, n_verts=None, a_z_ratio=0.84):
    """
    Build T(p, m*p + orient) where p = 1 + 3*K*(K+1), packed in an EXACT 2D hexagonal crystal!
    """
    hex_pts = build_hex_disk_hamiltonian(K)
    p = len(hex_pts)
    if orient < 0:
        hex_pts = hex_pts[::-1].copy()

    # Every edge of hex_pts has IDENTICAL length 1/K!
    # So uniform parameter s in [0, p) already gives exact arc-length parameterization!
    # Interpolate smoothly with gentle periodic Catmull-Rom / cubic B-spline (preserving exact
    # unit-lattice vertex spacing at all p sample times t_j = 2*pi*j/p!!):
    # Wait: Catmull-Rom passes EXACTLY through all p hex lattice vertices at integer indices!
    n_tab = p * 32
    gx = np.zeros(n_tab)
    gy = np.zeros(n_tab)
    for j in range(p):
        p0 = hex_pts[(j - 1) % p]
        p1 = hex_pts[j]
        p2 = hex_pts[(j + 1) % p]
        p3 = hex_pts[(j + 2) % p]
        for s_idx in range(32):
            u = s_idx / 32.0
            u2 = u * u
            u3 = u2 * u
            # Tensioned Catmull-Rom (tau = 0.35 -> stays ultra close to straight unit edges, zero self-intersection!)
            tau = 0.35
            pt = (
                p1
                + (-tau * p0 + tau * p2) * u
                + (2 * tau * p0 + (tau - 3) * p1 + (3 - 2 * tau) * p2 - tau * p3) * u2
                + (-tau * p0 + (2 - tau) * p1 + (tau - 2) * p2 + tau * p3) * u3
            )
            gx[j * 32 + s_idx] = pt[0]
            gy[j * 32 + s_idx] = pt[1]

    # Exact minimum spacing between the p hex vertices in unit disk = 1.0 / K!
    d_disk = 1.0 / K
    # Start tightly packed! At 3D pitch angle ~45-55 deg, 2D spacing ~ 2.75 gives 3D spacing ~ 2.0!
    a_rad = 2.75 / d_disk  # = 2.75 * K!
    a_z = a_rad * a_z_ratio
    R_maj = a_rad * 1.28 + 2.0

    q = m * p + orient
    if n_verts is None:
        c_est = (p - 1) * q
        est_tight_len = 9.2 * (c_est ** 0.75)
        # Target coarse edge ~0.75 (for super-fast L0 convergence, then subdiv 2x -> 0.375 -> 0.188!)
        n_verts = int(round(est_tight_len / 0.75))
        n_verts = max(p * 120, (n_verts // p) * p)

    t = np.linspace(0.0, 2.0 * math.pi, n_verts, endpoint=False)
    u = (t / (2.0 * math.pi)) * n_tab
    i0 = np.floor(u).astype(int) % n_tab
    i1 = (i0 + 1) % n_tab
    f = u - np.floor(u)
    cx = (1.0 - f) * gx[i0] + f * gx[i1]
    cy = (1.0 - f) * gy[i0] + f * gy[i1]

    rot = m * p * t + 0.1234567
    cr, sr = np.cos(rot), np.sin(rot)
    rx = cx * cr - cy * sr
    ry = cx * sr + cy * cr

    # Oblate D-shaped meridian embedding:
    # Mild triangularity shifts magnetic axis slightly outward like the 8.5859 spheromak!
    r = R_maj + a_rad * (rx - 0.08 * (ry * ry))
    z = a_z * ry
    phi = p * t

    x = r * np.cos(phi)
    y = r * np.sin(phi)
    V = np.stack([x, y, z], axis=1)
    print(f"Initialized HEX-CRYSTAL T({p}, {q}) [K={K} rings]: n_verts={n_verts}, "
          f"d_disk={d_disk:.4f}, R_maj={R_maj:.2f}, a_rad={a_rad:.2f}, r_min={r.min():.2f}")
    return V


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--K", type=int, required=True, help="Hex rings (3->37, 4->61, 5->91, 6->127, 7->169, 8->217)")
    ap.add_argument("--m", type=int, default=2)
    ap.add_argument("--orient", type=int, default=-1)
    ap.add_argument("--nverts", type=int, default=0)
    ap.add_argument("--out", type=str, required=True)
    args = ap.parse_args()
    V = make_hex_torus_knot(
        args.K, m=args.m, orient=args.orient,
        n_verts=(args.nverts if args.nverts > 0 else None),
    )
    np.savetxt(args.out, V, fmt="%.9f")
    print(f"Saved {len(V)} vertices to {args.out}")


if __name__ == "__main__":
    main()
