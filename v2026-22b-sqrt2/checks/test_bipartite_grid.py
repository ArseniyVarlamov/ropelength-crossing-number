import itertools
import numpy as np

def grid_diagram_determinant(X, O):
    """
    Given a grid diagram of size G x G:
      X[col] = row of X in column col (0..G-1)
      O[col] = row of O in column col (0..G-1)
    Vertical segment in column col connects X[col] to O[col] (OVER).
    Horizontal segment in row r connects col_X(r) to col_O(r) (UNDER).
    Checks if single component (knot) and returns (det, num_crossings, bridge_or_info).
    """
    G = len(X)
    row_to_Xcol = {r: c for c, r in enumerate(X)}
    row_to_Ocol = {r: c for c, r in enumerate(O)}
    
    # Check single component
    visited_cols = set()
    col = 0
    order = [] # ('V', col, r1, r2) and ('H', row, c1, c2)
    while col not in visited_cols:
        visited_cols.add(col)
        r1, r2 = X[col], O[col]
        order.append(('V', col, r1, r2))
        nxt_col = row_to_Xcol[r2]
        order.append(('H', r2, col, nxt_col))
        col = nxt_col
    if len(visited_cols) != G:
        return None
        
    # Crossings: vertical col c (between min(X[c],O[c]) and max(X[c],O[c])) OVER
    # horizontal row r (between min(cX, cO) and max(cX, cO))!
    M = len(order)
    crossings = [] # (v_seg_idx, tv, h_seg_idx, th)
    # Build lookup
    v_segs = [(i, item[1], item[2], item[3]) for i, item in enumerate(order) if item[0] == 'V']
    h_segs = [(i, item[1], item[2], item[3]) for i, item in enumerate(order) if item[0] == 'H']
    
    for vi, c, r1, r2 in v_segs:
        rmin, rmax = (r1, r2) if r1 < r2 else (r2, r1)
        for hi, r, c1, c2 in h_segs:
            cmin, cmax = (c1, c2) if c1 < c2 else (c2, c1)
            if rmin < r < rmax and cmin < c < cmax:
                tv = (r - r1) / (r2 - r1)
                th = (c - c1) / (c2 - c1)
                crossings.append((vi, tv, hi, th))
                
    num_c = len(crossings)
    if num_c < 3:
        return 1, num_c
        
    # Compute Wirtinger determinant at t = -1!
    # Under-crossings are ALL on horizontal segments!
    under_splits = [[] for _ in range(M)]
    for cid, (vi, tv, hi, th) in enumerate(crossings):
        under_splits[hi].append((th, cid))
    for lst in under_splits:
        lst.sort()
        
    cur_arc = 0
    cid_before = {}
    cid_after = {}
    seg_pieces = [[] for _ in range(M)]
    for s in range(M):
        prev_t = 0.0
        for t, cid in under_splits[s]:
            seg_pieces[s].append((prev_t, t, cur_arc))
            cid_before[cid] = cur_arc
            cur_arc = (cur_arc + 1) % num_c
            cid_after[cid] = cur_arc
            prev_t = t
        seg_pieces[s].append((prev_t, 1.0, cur_arc))
    assert cur_arc == 0
    
    mat = np.zeros((num_c, num_c), dtype=float)
    for cid, (vi, tv, hi, th) in enumerate(crossings):
        # Vertical segment has NO under-crossings, so it's a single arc!
        over_arc = seg_pieces[vi][0][2]
        mat[cid, over_arc] += 2
        mat[cid, cid_before[cid]] -= 1
        mat[cid, cid_after[cid]] -= 1
    det = abs(round(np.linalg.det(mat[:-1, :-1])))
    return int(det), num_c

# Test BIPARTITE grid diagrams of size G = 2N!
# In a bipartite grid diagram:
#   - Bottom rows: 0 .. N-1 (L_A)
#   - Top rows: N .. 2N-1 (L_B)
#   - Every vertical column connects one row in 0..N-1 to one row in N..2N-1!
#   Wait: in an oriented knot, EVERY vertex on L_A has 1 incoming vertical and 1 outgoing vertical!
#   So in column col, either (X in bottom, O in top) OR (X in top, O in bottom)!
#   More simply, as an UNORIENTED grid diagram:
#     Each column has ONE dot in {0..N-1} and ONE dot in {N..2N-1}!
#     Each row in {0..N-1} has TWO dots (two distinct columns)!
#     Each row in {N..2N-1} has TWO dots (two distinct columns)!
#   Let's check ALL bipartite grid diagrams for N = 3 (G = 6) and random sample for N = 4 (G = 8)!

import random

def test_bipartite_grid(N, num_trials=5000, seed=0):
    G = 2 * N
    rng = random.Random(seed)
    dets = {}
    for _ in range(num_trials):
        # Choose which N columns have X in bottom (0..N-1) and O in top (N..2N-1),
        # and which N columns have O in bottom and X in top!
        # Wait: every bottom row needs 1 X and 1 O! Every top row needs 1 X and 1 O!
        # So exactly N columns are "up" (X in bottom, O in top) and N columns are "down" (O in bottom, X in top)!
        up_cols = set(rng.sample(range(G), N))
        bot_X = list(range(N))
        bot_O = list(range(N))
        top_X = list(range(N, G))
        top_O = list(range(N, G))
        rng.shuffle(bot_X)
        rng.shuffle(bot_O)
        rng.shuffle(top_X)
        rng.shuffle(top_O)
        X = [0] * G
        O = [0] * G
        iu = idn = 0
        for c in range(G):
            if c in up_cols:
                X[c] = bot_X[iu]
                O[c] = top_O[iu]
                iu += 1
            else:
                O[c] = bot_O[idn]
                X[c] = top_X[idn]
                idn += 1
        out = grid_diagram_determinant(X, O)
        if out is None:
            continue
        det, nc = out
        if det not in dets or nc < dets[det][0]:
            dets[det] = (nc, X, O)
    return dets

for N in [3, 4, 5]:
    dets = test_bipartite_grid(N, num_trials=15000, seed=N)
    print(f"\nBipartite grid G = {2*N} (N = {N}): achievable dets (count={len(dets)}): max det = {max(dets.keys())}")
    print("  sample dets:", sorted(dets.keys())[:20])
    # Check specific alternating knots!
    # 3_1: det=3 (c=3, alpha=5)
    # 4_1: det=5 (c=4, alpha=6)
    # 5_1: det=5, 5_2: det=7 (c=5, alpha=7)
    # 6_1: det=9, 6_2: det=11, 6_3: det=13 (c=6, alpha=8)
    # 7_1..7_7: det up to 21 (c=7, alpha=9)
    # 8_18: det=45 (c=8, alpha=10)
    for d in [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29, 31, 37, 45]:
        if d in dets:
            print(f"    det={d:2d} achieved with nc={dets[d][0]}")
