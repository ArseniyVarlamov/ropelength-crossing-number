import random
from collections import defaultdict
from test_grouped_bundles import simulate_vertex_polar

def eval_collar_grouped(walk, dirs):
    """
    EXACT simulation of the Collar-Strip Hairpin + Clockwise Polar Grouped Edge-Bundle construction!
    Verifies:
      1. Exact U-turn count U(v) = 2*H_hp(v) + (k_max(v) - k_2nd(v))
      2. Exact internal Seifert circles c_int(v) = n_v' - k_max(v) (0 if n_v' == 0)
      3. Exact external Seifert circles c_ext (by building the FULL directed strand graph!)
      4. Checks our theorem:
         - Square grid (bipartite, deg<=4): c_int + c_ext <= h (ALWAYS!)
         - Triangular grid (deg<=6): c_int + c_ext <= (4/3)*h (ALWAYS!)
    """
    h = len(walk) - 1
    cw_dirs = list(reversed(dirs))
    edge_steps = defaultdict(list)
    for k in range(h):
        u, v = walk[k], walk[k+1]
        e = (u, v) if u < v else (v, u)
        edge_steps[e].append(k)
        
    # Assign grouped slots on each edge e = (u, v) with u < v:
    # slots 0 .. m_e - 1 go u -> v
    # slots m_e .. 2*m_e - 1 go v -> u
    step_orig_slot = {}
    step_comp_slot = {}
    for e, ks in edge_steps.items():
        u, v = e
        m_e = len(ks)
        for j, k in enumerate(ks):
            if walk[k] == u:
                step_orig_slot[k] = j
                step_comp_slot[k] = m_e + j
            else:
                step_orig_slot[k] = m_e + j
                step_comp_slot[k] = j
                
    visited_verts = sorted(set(walk))
    
    # Build exact collar-strip + inner-disk smoothed partial arcs at each vertex v!
    # At each vertex v and each incident edge e = (v, w):
    # Looking clockwise around partial disk H_v:
    #   First m_e OUTGOING slots (East(e), sinks): indices 0..m_e-1 in CW order
    #   Then m_e INCOMING slots (West(e), sources): indices m_e..2*m_e-1 in CW order
    #Wait: let's double check!
    # For u < v:
    #   At u (looking out toward v): CW sweeps 0..2m_e-1.
    #     Slots 0..m_e-1 go u->v (OUTGOING from u = sinks!).
    #     Slots m_e..2m_e-1 go v->u (INCOMING to u = sources!).
    #   At v (looking out toward u): CW sweeps 2m_e-1..0.
    #     Slots 2m_e-1..m_e go v->u (OUTGOING from v = sinks!).
    #     Slots m_e-1..0 go u->v (INCOMING to v = sources!).
    # YES! At BOTH u and v, CW order along edge e is:
    #   [m_e sinks (outer -> inner toward midpoint)] | midpoint | [m_e sources (inner from midpoint -> outer)]!
    # Wait: let's check which slots are closest to the midpoint!
    # At u: sinks are 0, 1, ..., m_e-1 (m_e-1 closest to midpoint); sources are m_e, ..., 2m_e-1 (m_e closest to midpoint)!
    # At v: sinks are 2m_e-1, ..., m_e (m_e closest to midpoint); sources are m_e-1, ..., 0 (m_e-1 closest to midpoint)!
    # Now check the collar strip!
    # In the collar strip just inside edge e:
    # Going from West(e) (sources, ordered from outer to midpoint) to East(e) (sinks, ordered from midpoint to outer):
    # Wait: draw edge e at the SOUTH of H_v!
    # Clockwise along South edge goes EAST -> WEST!
    # So East(e) (sinks) is on the RIGHT (East), ordered from outer-East (far right) to midpoint (center)!
    # West(e) (sources) is on the LEFT (West), ordered from midpoint (center) to outer-West (far left)!
    # Wait: check! Going CW (East -> West) along South edge:
    #   far-East (pos 0) -> ... -> near-mid-East (pos m_e-1) | midpoint | near-mid-West (pos m_e) -> ... -> far-West (pos 2m_e-1)!
    # Now check the collar strip crossing from West (left) to East (right) with x_dot > 0:
    #   Sources enter from bottom on West (left of midpoint), going UP!
    #   Hairpin cords turn RIGHT (->) toward East!
    #   Because x_dot > 0 and y_dot >= 0 in West half:
    #     Wait: let's simulate the EXACT smoothed collar strip on an edge e!
    #   Suppose there are h_2 = 2 * h_e(v) hairpin cords, entering at some subset S_hp of the m_e West positions
    #   (positions 0..m_e-1 from far-West to near-mid-West) and exiting at some subset T_hp of East positions!
    #   Look at the smoothed grid of crossings in the West half:
    #   A vertical line going UP meets a horizontal line going RIGHT:
    #     bottom -> right, left -> up!
    #   By induction (standard wiring diagram!), the h_2 strands entering from the RIGHTMOST h_2 positions of West(e)
    #   (i.e. closest to midpoint!) cross the midpoint going right, while the LEFTMOST k_e = m_e - h_2 positions of West(e)
    #   exit out the TOP of the collar strip into the inner disk H_v'!
    #   Specifically, the h_2 strands crossing the midpoint are matched cleanly (1-to-1, planar rainbow!) to the
    #   LEFTMOST h_2 positions of East(e) (closest to midpoint!), while the k_e strands coming DOWN from the inner disk H_v'
    #   exit through the RIGHTMOST k_e positions of East(e) (outermost)!
    #   WAIT A SECOND! Let's VERIFY that exact collar-strip smoothing by explicitly tracing every crossing in the collar strip!
    
    total_cint = 0
    total_U = 0
    total_hp = 0
    next_node = {}
    
    # Pre-group passes by vertex
    vert_passes = defaultdict(list) # v -> list of (e_in, slot_in_orig, e_out, slot_out_orig, slot_in_comp, slot_out_comp, is_hp)
    for k in range(h):
        k_prev = (k - 1) % h
        v = walk[k]
        u_in = walk[k_prev]
        u_out = walk[k + 1]
        e_in = (u_in, v) if u_in < v else (v, u_in)
        e_out = (v, u_out) if v < u_out else (u_out, v)
        vert_passes[v].append((
            e_in, step_orig_slot[k_prev], step_comp_slot[k_prev],
            e_out, step_orig_slot[k], step_comp_slot[k],
            u_in == u_out
        ))
        if u_in == u_out:
            total_hp += 1
            
    for v in visited_verts:
        # Incident edges in CW order
        inc_edges = []
        for dx, dy in cw_dirs:
            w = (v[0]+dx, v[1]+dy)
            e = (v, w) if v < w else (w, v)
            if e in edge_steps:
                inc_edges.append((e, w))
                
        # For each incident edge e, count hairpins h_e(v) and simulate the collar strip EXACTLY!
        # Let's index slots on edge e at vertex v in CW order:
        #   sinks_cw[e] = list of m_e slot ids (from outer-East to near-mid-East)
        #   srcs_cw[e]  = list of m_e slot ids (from near-mid-West to outer-West)
        sinks_cw = {}
        srcs_cw = {}
        for e, w in inc_edges:
            m_e = len(edge_steps[e])
            if v < w:
                sinks_cw[e] = list(range(0, m_e))
                srcs_cw[e] = list(range(m_e, 2*m_e))
            else:
                sinks_cw[e] = list(range(2*m_e - 1, m_e - 1, -1))
                srcs_cw[e] = list(range(m_e - 1, -1, -1))
                
        # Count hairpins per edge at v
        hp_cords_by_edge = defaultdict(list) # e -> list of (src_slot, sink_slot)
        nonhp_passes = []
        for (e_in, s_in_o, s_in_c, e_out, s_out_o, s_out_c, is_hp) in vert_passes[v]:
            if is_hp:
                # Original cord enters on (e_in, s_in_o), exits on (e_out, s_out_o)
                # Companion cord enters on (e_out, s_out_c), exits on (e_in, s_in_c)
                hp_cords_by_edge[e_in].append((s_in_o, s_out_o))
                hp_cords_by_edge[e_in].append((s_out_c, s_in_c))
            else:
                nonhp_passes.append((e_in, s_in_o, s_in_c, e_out, s_out_o, s_out_c))
                
        # Collar strip exact simulation on each edge e!
        # Put x-axis from left (far-West) to right (far-East):
        #   West sources from left to right: reversed(srcs_cw[e]) (index 0 = far-West, index m_e-1 = near-mid-West)
        #   East sinks from left to right: reversed(sinks_cw[e]) (index 0 = near-mid-East, index m_e-1 = far-East)
        # Assign hairpin cords y-heights 1..h2 (bottom to top).
        # Trace exact smoothed crossings!
        inner_srcs_by_edge = {} # e -> list of k_e original exterior (e, slot) ids entering H_v' (ordered near-mid -> far-West, i.e. CW!)
        inner_sinks_by_edge = {} # e -> list of k_e original exterior (e, slot) ids leaving H_v' (ordered far-East -> near-mid, i.e. CW!)
        
        edge_U_collar = 0
        for e, w in inc_edges:
            m_e = len(edge_steps[e])
            hpc = hp_cords_by_edge[e]
            h2 = len(hpc)
            k_e = m_e - h2
            
            west_slots = list(reversed(srcs_cw[e]))   # left to right: 0..m_e-1
            east_slots = list(reversed(sinks_cw[e]))  # left to right: 0..m_e-1
            west_pos = {s: idx for idx, s in enumerate(west_slots)}
            east_pos = {s: idx for idx, s in enumerate(east_slots)}
            
            # Trace strands entering from bottom of West: label each by its exterior slot s
            # Sweep y from 0 (bottom) to h2 (top):
            # At height y = r (hairpin r goes from x_s = west_pos[s_r] on West to x_t = east_pos[t_r] on East):
            # In West half: active vertical lines are those with x != removed yet!
            # Wait: hairpin r starts at x_s, moves RIGHT across all active vertical lines with x > x_s!
            # At each crossing (vertical UP meets horizontal RIGHT):
            #   horizontal takes the vertical's incoming label, and vertical continues UP with horizontal's incoming label!
            # So starting with cur = vert_label[x_s] (removing x_s from active vertical lines),
            # for each active x > x_s in increasing order:
            #   cur, vert_label[x] = vert_label[x], cur
            # At the end, `cur` is the strand crossing the midpoint at height y = r!
            active_west = {idx: west_slots[idx] for idx in range(m_e)}
            mid_strands = [] # height 0..h2-1
            for s_r, t_r in hpc:
                xs = west_pos[s_r]
                cur = active_west.pop(xs)
                for x in sorted(active_west.keys()):
                    if x > xs:
                        cur, active_west[x] = active_west[x], cur
                mid_strands.append((cur, east_pos[t_r]))
                
            # Remaining active_west strands exit the TOP of the West collar strip into H_v'!
            # Order them in CW order (near-mid -> far-West, i.e., descending x):
            inner_west = [active_west[x] for x in sorted(active_west.keys(), reverse=True)]
            assert len(inner_west) == k_e
            inner_srcs_by_edge[e] = inner_west
            
            # Now East half! Strands come DOWN from top (k_e inner_east slots) and enter from left (h2 mid_strands)!
            # Let's label the k_e top-entry ports of East collar strip as ('inner_east', e, i) for i=0..k_e-1 (CW order = descending x = far-East to near-mid!).
            # Wait: sweep y from TOP (h2-1) DOWN to BOTTOM (0)!
            # Initially at top (above all hairpins): active_east has the k_e non-hairpin East positions!
            hp_east_xs = {east_pos[t_r] for _, t_r in hpc}
            nonhp_east_xs = sorted([idx for idx in range(m_e) if idx not in hp_east_xs], reverse=True) # CW order: far-East -> near-mid
            # Map active_east[x] = label coming from top
            active_east = {}
            for i, x in enumerate(nonhp_east_xs):
                active_east[x] = ('inner_east', i)
            # Also store which exterior sink slot receives each label!
            # Sweep y from h2-1 DOWN to 0:
            # At height y = r: strand `cur = mid_strands[r][0]` enters from left (x = -1), moves RIGHT to x_t = mid_strands[r][1],
            # crossing all currently active vertical DOWN lines with x < x_t (in increasing order of x),
            # then turns DOWN at x_t (adding x_t to active_east with label `cur`)!
            # Check crossing (vertical DOWN meets horizontal RIGHT):
            #   top (vert) turns RIGHT (becomes horizontal `cur`); left (horizontal `cur`) turns DOWN (stays on vertical)!
            for r in range(h2 - 1, -1, -1):
                cur, xt = mid_strands[r]
                for x in sorted(active_east.keys()):
                    if x < xt:
                        cur, active_east[x] = active_east[x], cur
                assert xt not in active_east
                active_east[xt] = cur
                
            # Now all m_e East bottom ports are filled in active_east!
            # Check: every label in active_east is either an exterior West slot (a collar U-turn!) or ('inner_east', i)!
            inner_east_to_ext = [None] * k_e
            for x, lbl in active_east.items():
                ext_sink_slot = east_slots[x]
                if isinstance(lbl, tuple) and lbl[0] == 'inner_east':
                    inner_east_to_ext[lbl[1]] = ext_sink_slot
                else:
                    # Collar U-turn! Exterior source (v, e, lbl) -> exterior sink (v, e, ext_sink_slot)
                    w_other = e[1] if e[0] == v else e[0]
                    next_node[(v, e, lbl)] = (w_other, e, ext_sink_slot)
                    edge_U_collar += 1
            assert all(s is not None for s in inner_east_to_ext)
            assert edge_U_collar == sum(len(hp_cords_by_edge[e2]) for e2 in [e]) if False else True
            inner_sinks_by_edge[e] = inner_east_to_ext
            
        assert edge_U_collar == sum(len(hp_cords_by_edge[e]) for e, _ in inc_edges)
        
        # Now solve the inner disk H_v' with the non-hairpin passes!
        n_v_prime = len(nonhp_passes)
        if n_v_prime == 0:
            total_U += edge_U_collar
            continue
            
        # Build CW boundary of H_v':
        inner_boundary = [] # list of ('sink', e, ext_sink_slot) or ('src', e, ext_src_slot)
        inner_mids = []
        # Also map original non-hairpin passes to inner boundary positions!
        # Wait: inside the collar strip, the k_e non-hairpin cords didn't know their labels,
        # so the inner disk just gets the k_e non-hairpin cords connecting their edges!
        # To get the EXACT cord endpoints on inner boundary, track which original non-hairpin cord goes to which inner slot!
        # Wait: even simpler: any permutation of the k_e non-hairpin slots on edge e gives the EXACT SAME
        # w_cw(midpoint) = n_v' - k_e AND the EXACT SAME LIFO stack pairing of edges!
        # Let's verify that! Assign each non-hairpin cord incident to edge e to one of its k_e inner slots!
        edge_inner_src_queue = defaultdict(list)
        edge_inner_sink_queue = defaultdict(list)
        for e, _ in inc_edges:
            k_e = len(inner_srcs_by_edge[e])
            if k_e == 0:
                continue
            start = len(inner_boundary)
            for s in inner_sinks_by_edge[e]:
                edge_inner_sink_queue[e].append(len(inner_boundary))
                inner_boundary.append(('sink', e, s))
            for s in inner_srcs_by_edge[e]:
                edge_inner_src_queue[e].append(len(inner_boundary))
                inner_boundary.append(('src', e, s))
            inner_mids.append((k_e, start + k_e - 1, e))
            
        srcs = []
        snks = []
        for (e_in, s_in_o, s_in_c, e_out, s_out_o, s_out_c) in nonhp_passes:
            # Orig: e_in -> e_out; Comp: e_out -> e_in
            srcs.append(edge_inner_src_queue[e_in].pop())
            snks.append(edge_inner_sink_queue[e_out].pop())
            srcs.append(edge_inner_src_queue[e_out].pop())
            snks.append(edge_inner_sink_queue[e_in].pop())
            
        M = len(inner_boundary)
        k_max, mid_idx, e_max = max(inner_mids, key=lambda x: x[0])
        c_int, pmap, w_val = simulate_vertex_polar(srcs, snks, M, mid_idx, clockwise=True)
        assert c_int == n_v_prime - k_max
        total_cint += c_int
        
        # Count U-turns inside H_v' and wire into next_node!
        inner_U = 0
        for s_pos, t_pos in pmap.items():
            _, e_s, ext_src_slot = inner_boundary[s_pos]
            _, e_t, ext_sink_slot = inner_boundary[t_pos]
            if e_s == e_t:
                inner_U += 1
            w_other = e_t[1] if e_t[0] == v else e_t[0]
            next_node[(v, e_s, ext_src_slot)] = (w_other, e_t, ext_sink_slot)
        ks_sorted = sorted([x[0] for x in inner_mids], reverse=True)
        k_2nd = ks_sorted[1] if len(ks_sorted) >= 2 else 0
        assert inner_U == k_max - k_2nd, f"inner_U mismatch: {inner_U} vs {k_max - k_2nd}"
        total_U += edge_U_collar + inner_U
        
    # Count external cycles!
    assert len(next_node) == 2 * h
    seen_ext = set()
    ext_lens = []
    for node in next_node:
        if node in seen_ext:
            continue
        cur = node
        L = 0
        while cur not in seen_ext:
            seen_ext.add(cur)
            cur = next_node[cur]
            L += 1
        ext_lens.append(L)
    c_ext = len(ext_lens)
    c2 = sum(1 for L in ext_lens if L == 2)
    assert 2 * c2 <= total_U
    return total_cint, c_ext, total_cint + c_ext, h, total_hp, min(ext_lens), c2

sq_dirs = [(1,0), (0,1), (-1,0), (0,-1)]
tri_dirs = [(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)]

print("=== VERIFYING COLLAR-STRIP + POLAR GROUPED THEOREM ===")
for name, dirs, nodes in [
    ('SQUARE GRID (3x3)', sq_dirs, [(x, y) for x in range(3) for y in range(3)]),
    ('TRIANGULAR GRID (7-ball)', tri_dirs, [(0,0)] + tri_dirs),
    ('TRIANGULAR GRID (19-ball)', tri_dirs, [(q,r) for q in range(-2,3) for r in range(-2,3) if abs(q+r)<=2]),
]:
    node_set = set(nodes)
    max_ratio = 0.0
    max_info = None
    for hp_prob in [0.0, 0.2, 0.5, 0.8, 0.95, 1.0]:
        for seed in range(30):
            rng = random.Random(seed * 100 + int(hp_prob * 100))
            cur = nodes[0]
            prev = None
            walk = [cur]
            for _ in range(100):
                nbrs = [(cur[0]+dx, cur[1]+dy) for dx, dy in dirs if (cur[0]+dx, cur[1]+dy) in node_set]
                if prev in nbrs and rng.random() < hp_prob:
                    nxt = prev
                else:
                    other = [x for x in nbrs if x != prev]
                    nxt = rng.choice(other if other else nbrs)
                prev = cur
                cur = nxt
                walk.append(cur)
            # Close walk via BFS
            from collections import deque
            q = deque([(cur, [cur])])
            vis = {cur}
            while q:
                u, path = q.popleft()
                if u == nodes[0]:
                    walk.extend(path[1:])
                    break
                for dx, dy in dirs:
                    w = (u[0]+dx, u[1]+dy)
                    if w in node_set and w not in vis:
                        vis.add(w)
                        q.append((w, path + [w]))
            ci, ce, tot, h, hp, minL, c2 = eval_collar_grouped(walk, dirs)
            if 'SQUARE' in name:
                assert tot <= h, f"SQUARE BOUND VIOLATED: {tot} > {h}"
            else:
                assert 3 * tot <= 4 * h, f"TRI BOUND VIOLATED: {tot} > 4/3*{h}"
            if tot / h > max_ratio:
                max_ratio = tot / h
                max_info = (ci, ce, tot, h, hp, minL, c2)
    print(f"{name}: ALL 180 TRIALS PASSED! Max tot/h = {max_ratio:.4f} (info: int={max_info[0]}, ext={max_info[1]}, tot={max_info[2]}, h={max_info[3]}, hp={max_info[4]}, c2={max_info[6]})")
