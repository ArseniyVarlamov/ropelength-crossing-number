import random
from collections import defaultdict

# Wait: let's test the EXACT Seifert circle count (c_int + c_ext) for the
# GROUPED EDGE-BUNDLE construction on planar graphs (triangular grid, square grid, general planar graphs)!

# First, check task-42 status wasn't needed here, let's build a clean exact simulator!

def simulate_vertex_polar(sources, sinks, M, x0_interval, clockwise=True):
    """
    Exact polar special-cord Seifert smoothing at one vertex.
    Returns (c_int, partial_arcs_dict: source_pos -> sink_pos, w_x0).
    """
    m = len(sources)
    if clockwise:
        order = [(x0_interval + 1 + j) % M for j in range(M)]
    else:
        order = [(x0_interval - j) % M for j in range(M)]
    pos_to_idx = {p: idx for idx, p in enumerate(order)}
    
    s_idx = [pos_to_idx[s] for s in sources]
    t_idx = [pos_to_idx[t] for t in sinks]
    
    active = {b: ('rho', b) for b in range(m) if s_idx[b] > t_idx[b]}
    w_x0 = len(active)
    edges = {}
    events = {}
    for a in range(m):
        events[s_idx[a]] = ('source', a)
        events[t_idx[a]] = ('sink', a)
        
    for j in range(M):
        etype, a = events[j]
        if etype == 'source':
            above = sorted([b for b in active if b > a])
            cur = ('source', a)
            for b in reversed(above):
                cur, active[b] = active[b], cur
            active[a] = cur
        else:
            above = sorted([b for b in active if b > a])
            cur = active.pop(a)
            for b in above:
                cur, active[b] = active[b], cur
            edges[cur] = ('sink', a)
            
    for b, origin in active.items():
        edges[origin] = ('rho', b)
        
    partial_pos = {} # source pos -> sink pos
    visited_rho = set()
    for a in range(m):
        cur = ('source', a)
        while True:
            nxt = edges[cur]
            if nxt[0] == 'sink':
                partial_pos[sources[a]] = sinks[nxt[1]]
                break
            else:
                visited_rho.add(nxt[1])
                cur = nxt
                
    remaining_rho = set(active.keys()) - visited_rho
    c_int = 0
    seen = set()
    for b in remaining_rho:
        if b in seen:
            continue
        c_int += 1
        cur = ('rho', b)
        while cur[1] not in seen:
            seen.add(cur[1])
            cur = edges[cur]
            
    return c_int, partial_pos, w_x0

def build_random_walk_on_grid(grid_type='tri', length=60, seed=0):
    """
    Generate a closed walk of `length` edges on a 2D planar graph (tri or sq)
    and compute EXACT Seifert circle counts for:
    (1) Interleaved blackboard reverse parallel (Theorem A: exact 2h - 2V + 2)
    (2) Grouped edge-bundle reverse parallel (all u->v on West, all v->u on East!)
    """
    rng = random.Random(seed)
    if grid_type == 'sq':
        dirs = [(1,0), (0,1), (-1,0), (0,-1)]
    elif grid_type == 'tri':
        # 6 neighbors in axial coordinates (q, r) in CCW order
        dirs = [(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)]
    elif grid_type == 'hex':
        # Honeycomb (bipartite degree 3)
        pass
    
    # Random closed walk on a small box so multiplicities m_e are LARGE (worst case!)
    # Use a 2x2 or 3x3 torus-like bounded region (embedded in R^2!)
    if grid_type == 'sq':
        nodes = [(x, y) for x in range(3) for y in range(3)]
    else:
        nodes = [(q, r) for q in range(-1, 2) for r in range(-1, 2) if abs(q+r) <= 1]
    node_set = set(nodes)
    
    # Build an Eulerian-like closed walk
    cur = nodes[0]
    walk = [cur]
    for step in range(length - 2):
        nbrs = [(cur[0]+dx, cur[1]+dy) for dx, dy in dirs if (cur[0]+dx, cur[1]+dy) in node_set]
        cur = rng.choice(nbrs)
        walk.append(cur)
    # Close walk back to nodes[0] via BFS shortest path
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
    # Walk is [v_0, v_1, ..., v_h] with v_h == v_0
    h = len(walk) - 1
    
    # For each undirected edge e = (u, v) with u < v, list the passes traversing e
    # Each step k goes walk[k] -> walk[k+1].
    # At each vertex v, incident directions in CLOCKWISE order around v:
    cw_dirs = list(reversed(dirs))
    
    # Group passes by undirected edge
    edge_steps = defaultdict(list) # (u, v) with u < v -> list of step indices k
    for k in range(h):
        u, v = walk[k], walk[k+1]
        e = (u, v) if u < v else (v, u)
        edge_steps[e].append(k)
        
    # Check both modes: 'interleaved' and 'grouped'
    results = {}
    for mode in ['interleaved', 'grouped']:
        # At each vertex v, lay out boundary endpoints in CLOCKWISE order around partial disk S_v
        # Each exterior strand has a unique ID: (e, slot_idx, direction_from_u_to_v: bool)
        # Wait: let's label each half-edge strand entering/leaving v!
        # Along undirected edge e = (u, v) with u < v, there are m_e passes (so 2*m_e strands: m_e going u->v, m_e going v->u).
        # Let's place slots 0 .. 2*m_e - 1 along the transverse cut of e, ordered from LEFT to RIGHT when looking from u to v!
        # When looking from u to v:
        #   - At u, going CLOCKWISE around S_u sweeps across edge e from LEFT to RIGHT (slot 0 -> 2*m_e - 1)!
        #     Wait: stand at center of S_u looking OUT toward v (North):
        #     Clockwise along boundary of S_u at North goes WEST (left) -> EAST (right)! YES!
        #   - At v, going CLOCKWISE around S_v sweeps across edge e (which is South of v):
        #     Looking from center of S_v toward u (South), clockwise goes EAST -> WEST!
        #     Notice: EAST when looking from u to v is RIGHT (slot 2*m_e - 1), and WEST is LEFT (slot 0)!
        #     So at v, clockwise sweeps from slot (2*m_e - 1) DOWN TO 0!
        
        # Assign each step k (and its companion) to a slot on its undirected edge e!
        # Wait: let's check both modes:
        #   In 'interleaved' (blackboard left-shifted):
        #     Each step k gets 2 adjacent slots (2*j, 2*j+1):
        #     Wait: if step k goes u->v (UP), companion is to LEFT (slot 2*j, going v->u), orig is RIGHT (slot 2*j+1, going u->v).
        #     If step k goes v->u (DOWN), orig is to LEFT (slot 2*j, going v->u), companion is RIGHT (slot 2*j+1, going u->v).
        #     Notice in BOTH cases: slot 2*j goes v->u, slot 2*j+1 goes u->v!
        #   In 'grouped':
        #     Slots 0 .. m_e - 1 ALL go u->v!
        #     Slots m_e .. 2*m_e - 1 ALL go v->u!
        #     (Wait: check clockwise at u (0 -> 2m-1): first m_e OUTGOING (u->v, sinks '-'), then m_e INCOMING (v->u, sources '+')!)
        #     (Check clockwise at v (2m-1 -> 0): first m_e OUTGOING (v->u, sinks '-'), then m_e INCOMING (u->v, sources '+')!)
        
        step_orig_slot = {} # step k -> slot on edge e(k)
        step_comp_slot = {} # step k -> slot on edge e(k)
        for e, ks in edge_steps.items():
            u, v = e
            m_e = len(ks)
            if mode == 'interleaved':
                for j, k in enumerate(ks):
                    if walk[k] == u: # u -> v
                        step_orig_slot[k] = 2*j + 1
                        step_comp_slot[k] = 2*j
                    else: # v -> u
                        step_orig_slot[k] = 2*j
                        step_comp_slot[k] = 2*j + 1
            else: # grouped: 0..m_e-1 go u->v, m_e..2m_e-1 go v->u
                for j, k in enumerate(ks):
                    if walk[k] == u: # orig goes u->v
                        step_orig_slot[k] = j
                        step_comp_slot[k] = m_e + j
                    else: # orig goes v->u
                        step_orig_slot[k] = m_e + j
                        step_comp_slot[k] = j
                        
        # Now build the vertex cord diagrams and global exterior graph!
        visited_verts = sorted(set(walk))
        # Map (v, e, slot) -> boundary position index at v
        vert_boundary = {} # v -> list of (e, slot) in clockwise order
        vert_pos_lookup = {} # (v, e, slot) -> pos
        vert_edge_midpoints = {} # v -> list of (m_e, interval_idx_at_midpoint)
        
        for v in visited_verts:
            blist = []
            mids = []
            for dx, dy in cw_dirs:
                w = (v[0]+dx, v[1]+dy)
                e = (v, w) if v < w else (w, v)
                if e not in edge_steps:
                    continue
                m_e = len(edge_steps[e])
                if v < w: # v is u, sweep 0 .. 2m_e - 1
                    slots = list(range(2*m_e))
                else: # v is v, sweep 2m_e - 1 .. 0
                    slots = list(range(2*m_e - 1, -1, -1))
                start_pos = len(blist)
                for s in slots:
                    vert_pos_lookup[(v, e, s)] = len(blist)
                    blist.append((e, s))
                # Midpoint interval is between index start_pos + m_e - 1 and start_pos + m_e
                mids.append((m_e, start_pos + m_e - 1))
            vert_boundary[v] = blist
            vert_edge_midpoints[v] = mids
            
        # Collect passes at each vertex v: step k-1 enters v, step k leaves v
        vert_cords = defaultdict(lambda: ([], [])) # v -> (sources, sinks)
        for k in range(h):
            k_prev = (k - 1) % h
            v = walk[k]
            u_in = walk[k_prev]
            u_out = walk[k + 1]
            e_in = (u_in, v) if u_in < v else (v, u_in)
            e_out = (v, u_out) if v < u_out else (u_out, v)
            
            # Original pass: enters v on (e_in, orig_slot), leaves v on (e_out, orig_slot)
            s_orig = vert_pos_lookup[(v, e_in, step_orig_slot[k_prev])]
            t_orig = vert_pos_lookup[(v, e_out, step_orig_slot[k])]
            # Companion pass: enters v on (e_out, comp_slot), leaves v on (e_in, comp_slot)
            s_comp = vert_pos_lookup[(v, e_out, step_comp_slot[k])]
            t_comp = vert_pos_lookup[(v, e_in, step_comp_slot[k_prev])]
            
            vert_cords[v][0].extend([s_orig, s_comp])
            vert_cords[v][1].extend([t_orig, t_comp])
            
        # Solve each vertex!
        total_cint = 0
        # Global directed graph on exterior strands (v, e, slot)
        # Exterior track connects (u, e, slot) -> (v, e, slot) if slot goes u->v!
        next_node = {} # (v_at, e, slot) -> next (v_at, e, slot)
        
        for v in visited_verts:
            srcs, snks = vert_cords[v]
            M = len(vert_boundary[v])
            if mode == 'interleaved':
                # Use CCW with x0 at gap 0 (between sink and source)
                c_int, pmap, w_val = simulate_vertex_polar(srcs, snks, M, 0, clockwise=False)
            else:
                # Try midpoint of heaviest edge (both CW and CCW, or best over all x0!)
                best = None
                for orient in [True, False]:
                    for m_e, mid_idx in vert_edge_midpoints[v]:
                        c_i, pm, wv = simulate_vertex_polar(srcs, snks, M, mid_idx, clockwise=orient)
                        if best is None or c_i < best[0]:
                            best = (c_i, pm, wv)
                c_int, pmap, w_val = best
            total_cint += c_int
            # Add internal partial Seifert arcs to global graph:
            # pmap maps source pos (entering v) -> sink pos (leaving v)
            for s_pos, t_pos in pmap.items():
                e_s, slot_s = vert_boundary[v][s_pos]
                e_t, slot_t = vert_boundary[v][t_pos]
                # Leaving v on (e_t, slot_t), traverse edge e_t to the OTHER endpoint w_other!
                w_other = e_t[1] if e_t[0] == v else e_t[0]
                next_node[(v, e_s, slot_s)] = (w_other, e_t, slot_t)
                
        # Count external cycles!
        seen_ext = set()
        c_ext = 0
        for node in next_node:
            if node in seen_ext:
                continue
            c_ext += 1
            cur = node
            while cur not in seen_ext:
                seen_ext.add(cur)
                cur = next_node[cur]
                
        results[mode] = (total_cint, c_ext, total_cint + c_ext, h, len(visited_verts))
    return results

print("=== COMPARING INTERLEAVED (Theorem A) vs GROUPED EDGE-BUNDLES ===")
for gtype in ['sq', 'tri']:
    print(f"\nGrid type: {gtype}")
    max_ratio_inter = 0
    max_ratio_group = 0
    for seed in range(20):
        res = build_random_walk_on_grid(gtype, length=120, seed=seed)
        ci1, ce1, tot1, h, V = res['interleaved']
        ci2, ce2, tot2, h, V = res['grouped']
        assert tot1 == 2*h - 2*V + 2, f"Theorem A mismatch! {tot1} vs {2*h - 2*V + 2}"
        max_ratio_inter = max(max_ratio_inter, tot1 / h)
        max_ratio_group = max(max_ratio_group, tot2 / h)
        if seed < 5:
            print(f"  seed={seed:2d} h={h:3d} V={V:2d} | INTER: int={ci1:3d} ext={ce1:3d} tot={tot1:3d} ({tot1/h:.3f}h) | GROUP: int={ci2:3d} ext={ce2:3d} tot={tot2:3d} ({tot2/h:.3f}h)")
    print(f"  MAX ratio over 20 runs: INTER = {max_ratio_inter:.4f} h | GROUP = {max_ratio_group:.4f} h")
