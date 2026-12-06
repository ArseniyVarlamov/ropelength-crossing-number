import itertools
import random
import math

def compute_w(sources, sinks, M):
    """
    Endpoints are integers 0..M-1 clockwise around circle.
    sources[k] -> sinks[k] for k=0..m-1.
    w_cw[i] = number of cords whose clockwise arc from sources[k] to sinks[k]
              contains the open interval (i, i+1 mod M).
    """
    m = len(sources)
    w_cw = [0] * M
    for s, t in zip(sources, sinks):
        i = s
        while i != t:
            w_cw[i] += 1
            i = (i + 1) % M
    return w_cw

def simulate_polar_seifert(sources, sinks, M, x0_interval, clockwise=True):
    """
    Exact simulation of the Polar Special-Cord construction and its Seifert smoothing!
    Place x0 in open interval (x0_interval, x0_interval+1 mod M).
    Map endpoints to angles in (0, 2*pi) ordered along the chosen orientation starting after x0.
    Each cord k gets radius r_k (distinct) and goes monotonically from theta(s_k) to theta(t_k).
    Actually, let's compute the EXACT Seifert circles by tracing the planar graph of crossings!
    """
    m = len(sources)
    # Order positions 0..M-1 starting from (x0_interval + 1) in chosen direction
    if clockwise:
        order = [(x0_interval + 1 + j) % M for j in range(M)]
    else:
        order = [(x0_interval - j) % M for j in range(M)]
    pos_to_idx = {p: idx for idx, p in enumerate(order)}
    
    # In polar coords (r, theta), theta in [0, M) increasing in chosen direction.
    # Ray rho is at theta = -0.5 (equiv M - 0.5).
    # Cord k starts at (R_max, idx_s), goes inward to (r_k, idx_s + eps_k),
    # goes around at r_k to (r_k, idx_t - eps_k), goes outward to (R_max, idx_t).
    # Assign distinct radii r_k = k + 1 (1..m), outer boundary at m + 1.
    # Every crossing occurs when a radial leg of cord a (at theta ~ p_a, spanning r in [r_a, m+1])
    # crosses the circular arc of cord b (at r = r_b > r_a) whose angular span contains p_a!
    
    # Wait: let's build the exact directed graph after oriented smoothing!
    # At each theta = j (0..M-1), there is one radial leg belonging to some cord a (either entering at s_a or exiting at t_a).
    # That radial leg crosses all circular arcs of cords b with r_b > r_a whose circular arc passes theta = j!
    # Let's check the EXACT crossings!
    
    s_idx = [pos_to_idx[s] for s in sources]
    t_idx = [pos_to_idx[t] for t in sinks]
    
    # Circular arc of cord b covers integer theta = j if:
    # - Case A (s_b < t_b): s_b < j < t_b (wait: doesn't cross j=s_b or j=t_b except at endpoints)
    # - Case B (s_b > t_b): j > s_b or j < t_b (wraps around rho!)
    def arc_covers(b, j):
        sb, tb = s_idx[b], t_idx[b]
        if sb < tb:
            return sb < j < tb
        else:
            return j > sb or j < tb

    # Note: the ray rho is between j = M-1 and j = 0.
    # Cord b crosses rho iff s_idx[b] > t_idx[b].
    w_x0 = sum(1 for b in range(m) if s_idx[b] > t_idx[b])
    
    # Now build the exact smoothed permutation / cycles!
    # Think of sweeping theta from 0 to M-1 (and wrapping from M-1 back to 0)!
    # Between j-1 and j, the active strands are the cords b whose circular arc covers (j-1, j).
    # At theta = j, one boundary endpoint arrives (if j is a source s_a) or leaves (if j is a sink t_a).
    # Let's represent the strands at each slice between integer positions, ordered by radius r (1..m, from inner to outer)!
    # Actually, let's check what happens to the strands sorted by radius at theta = j:
    # - If j = s_a (source entering from outside r=m+1 down to r=r_a):
    #   It enters from outside, crosses every active strand b with r_b > r_a (going from outside to inside),
    #   and turns to follow r = r_a!
    #   Wait: at a crossing where a strand going INWARD (and slightly +theta) meets a strand going +theta at constant r_b:
    #   After oriented smoothing:
    #   - Incoming from left (r_b) turns INWARD (continues going down in r)!
    #   - Incoming from outside turns to continue RIGHT at r_b!
    #   Let's double check! Draw it:
    #     Horizontal arrow: left -> right at y = r_b.
    #     Diagonal arrow (going down-right): top-left -> bottom-right.
    #     Oriented smoothing connects:
    #       top-left -> right (stays at r_b!)
    #       left -> bottom-right (continues going down!)
    #   YES!! So at EVERY crossing along the inward leg of s_a:
    #     The strand at the outermost crossed radius takes the incoming boundary endpoint,
    #     each active strand b (r_b > r_a) shifts DOWN to the next smaller active radius,
    #     and the innermost active strand > r_a shifts down into slot r_a!!
    # - If j = t_a (sink exiting from r=r_a up to outside r=m+1):
    #   Diagonal arrow going UP-RIGHT from r_a to m+1 crosses every active strand b with r_b > r_a!
    #   Draw it:
    #     Horizontal arrow: left -> right at y = r_b.
    #     Diagonal arrow (going up-right): bottom-left -> top-right.
    #     Oriented smoothing connects:
    #       bottom-left -> right (stays at r_b!)
    #       left -> top-right (continues going UP!)
    #   So at a sink t_a:
    #     The strand at r_a moves UP into the next active slot > r_a, ...,
    #     and the outermost active slot exits to the boundary sink t_a!!
    
    # WHOA!! That's SO CLEAN! Notice that the permutation of active slots doesn't even depend on r_a!
    # WAIT A SECOND!! CHECK THAT!!
    # When a source enters at radius r_a:
    #   Wait: active slots above r_a are shifted down by 1, boundary enters the outermost active slot (or r_a if none above).
    #   Active slots BELOW r_a are UNTOUCHED!
    # When a sink exits from radius r_a:
    #   Active slots above r_a (plus r_a) shift UP by 1, outermost exits to boundary!
    #   Active slots BELOW r_a are UNTOUCHED!
    
    # Let's simulate this EXACTLY as a bipartite/directed graph!
    # Vertices: boundary sources S_0..S_{m-1}, boundary sinks T_0..T_{m-1},
    # and cut-points on the ray rho: R_b for each cord b crossing rho (s_idx[b] > t_idx[b]).
    
    # Start at ray rho (theta = -0.5): active slots are {b : s_idx[b] > t_idx[b]}.
    # Each active slot holds a "origin label": ('rho', b).
    active = {b: ('rho', b) for b in range(m) if s_idx[b] > t_idx[b]}
    
    # Map from origin label -> destination label
    # Destinations can be ('sink', a) or ('rho_end', b)
    edges = {}
    
    # Build lookup from j -> ('source', a) or ('sink', a)
    events = {}
    for a in range(m):
        events[s_idx[a]] = ('source', a)
        events[t_idx[a]] = ('sink', a)
        
    for j in range(M):
        etype, a = events[j]
        # Radii are simply the cord index (or a permutation of 0..m-1); let r_a = a
        if etype == 'source':
            assert a not in active
            above = sorted([b for b in active if b > a])
            # Boundary ('source', a) enters from outside (above all)
            cur = ('source', a)
            for b in reversed(above):
                # cur takes slot b; old owner of slot b continues downward
                cur, active[b] = active[b], cur
            active[a] = cur
        else: # sink
            assert a in active
            above = sorted([b for b in active if b > a])
            cur = active.pop(a)
            for b in above:
                cur, active[b] = active[b], cur
            edges[cur] = ('sink', a)
            
    # At the end (back at ray rho), active keys must be the exact same set of cords crossing rho!
    expected_rho = {b for b in range(m) if s_idx[b] > t_idx[b]}
    assert set(active.keys()) == expected_rho
    for b, origin in active.items():
        edges[origin] = ('rho', b)
        
    # Now trace components!
    # 1. Partial Seifert arcs: start at ('source', a), follow edges until ('sink', c)
    partial_arcs = {}
    visited_rho = set()
    partial_rho_crossings = 0
    for a in range(m):
        cur = ('source', a)
        while True:
            nxt = edges[cur]
            if nxt[0] == 'sink':
                partial_arcs[a] = nxt[1]
                break
            else:
                assert nxt[0] == 'rho'
                visited_rho.add(nxt[1])
                partial_rho_crossings += 1
                cur = nxt
                
    # 2. Internal Seifert circles: cycles on remaining ('rho', b) nodes!
    remaining_rho = expected_rho - visited_rho
    internal_circles = []
    seen = set()
    for b in remaining_rho:
        if b in seen:
            continue
        cyc = []
        cur = ('rho', b)
        while cur[1] not in seen:
            seen.add(cur[1])
            cyc.append(cur[1])
            cur = edges[cur]
        internal_circles.append(cyc)
        
    return len(internal_circles), partial_rho_crossings, w_x0, partial_arcs, internal_circles

# Test on 2000 random cord diagrams!
random.seed(42)
violations = 0
max_ratio_general = 0
for trial in range(2000):
    m = random.randint(1, 8)
    M = 2 * m
    pts = list(range(M))
    random.shuffle(pts)
    sources = pts[:m]
    sinks = pts[m:]
    w_cw = compute_w(sources, sinks, M)
    w_ccw = [m - x for x in w_cw]
    
    # Test EVERY x0 and BOTH orientations
    for orient_cw in [True, False]:
        w = w_cw if orient_cw else w_ccw
        for x0 in range(M):
            c_int, p_cross, w_val, parcs, icircs = simulate_polar_seifert(sources, sinks, M, x0, orient_cw)
            assert w_val == w[x0]
            if c_int + p_cross > w_val:
                violations += 1
            # Check exact equality: sum(len(cyc)) + p_cross == w_val
            assert sum(len(c) for c in icircs) + p_cross == w_val

    best_w = min(min(w_cw), min(w_ccw))
    assert best_w <= (m - 1) // 2

print(f"General random tests (2000 diagrams): violations = {violations}, ALL ASSERTIONS PASSED!")

# Now test REVERSE-PARALLEL ribbon configurations!
# n ribbons -> 2n cords! Each ribbon has two adjacent ends (s_i, s_i') and (t_i', t_i)
# where s_i (orig in), s_i' (comp out), t_i (orig out), t_i' (comp in).
print("\nTesting reverse-parallel ribbon configurations:")
for n in range(1, 7):
    max_best_cint = 0
    max_best_w = 0
    for trial in range(500):
        # 2n ribbon ends placed randomly on circle, each expanded to 2 adjacent points
        ends = list(range(2 * n))
        random.shuffle(ends)
        # Pair ends[2i] (orig start) with ends[2i+1] (orig end)
        # At each ribbon end, randomly choose orientation of pair (orig, comp) vs (comp, orig)
        # Wait: let's test BOTH arbitrary flips (twisted ribbons) and consistent untwisted ribbons!
        sources = []
        sinks = []
        # Map each ribbon end e to positions 2e and 2e+1
        for i in range(n):
            e_start = ends[2*i]
            e_end = ends[2*i + 1]
            flip1 = random.choice([0, 1])
            flip2 = random.choice([0, 1])
            # orig goes from s_orig to t_orig
            s_orig = 2*e_start + flip1
            t_comp = 2*e_start + (1 - flip1)
            t_orig = 2*e_end + flip2
            s_comp = 2*e_end + (1 - flip2)
            sources.extend([s_orig, s_comp])
            sinks.extend([t_orig, t_comp])
        M = 4 * n
        w_cw = compute_w(sources, sinks, M)
        w_ccw = [2*n - x for x in w_cw]
        best_w = min(min(w_cw), min(w_ccw))
        best_cint = 999
        for orient_cw in [True, False]:
            for x0 in range(M):
                c_int, p_cross, w_val, parcs, icircs = simulate_polar_seifert(sources, sinks, M, x0, orient_cw)
                if c_int < best_cint:
                    best_cint = c_int
        max_best_w = max(max_best_w, best_w)
        max_best_cint = max(max_best_cint, best_cint)
    print(f"  n={n} ribbons (2n={2*n} cords): max(min w) = {max_best_w}, max(min c_int) = {max_best_cint}, bound (n-1) = {n-1}")
