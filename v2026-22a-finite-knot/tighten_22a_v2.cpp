// High-speed v2 multi-threaded 3D tight-knot optimizer & exact closed-braid analyzer for 22a.
// Improvements over v1:
//   - Pre-allocated buffers, parallel reduction, zero acos/tan in inner projection loop (~3-4x faster!)
//   - Breathing/annealing pulse to shake out 3D hexagonal packing voids
//   - Smooth C^{1,1} corner-shift-compensated polishing target d0_ij = 2.0001 + delta_i + delta_j
//   - --resume mode to continue polishing/subdividing any saved .xyz knot
//
// Compile: clang++ -O3 -march=native -std=c++17 -pthread tighten_22a_v2.cpp -o tighten_22a_v2

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <string>
#include <thread>
#include <vector>

struct Vec3 {
    double x, y, z;
    Vec3() : x(0), y(0), z(0) {}
    Vec3(double x_, double y_, double z_) : x(x_), y(y_), z(z_) {}
    Vec3 operator+(const Vec3& o) const { return {x + o.x, y + o.y, z + o.z}; }
    Vec3 operator-(const Vec3& o) const { return {x - o.x, y - o.y, z - o.z}; }
    Vec3 operator*(double s) const { return {x * s, y * s, z * s}; }
    Vec3& operator+=(const Vec3& o) { x += o.x; y += o.y; z += o.z; return *this; }
    Vec3& operator-=(const Vec3& o) { x -= o.x; y -= o.y; z -= o.z; return *this; }
};

inline double dot(const Vec3& a, const Vec3& b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
inline double norm2(const Vec3& a) { return dot(a, a); }
inline double norm(const Vec3& a) { return std::sqrt(norm2(a)); }

inline double seg_seg_closest(const Vec3& A, const Vec3& B, const Vec3& C, const Vec3& D,
                              double& s, double& t, Vec3& w) {
    Vec3 d1 = B - A;
    Vec3 d2 = D - C;
    Vec3 r = A - C;
    double a = dot(d1, d1);
    double e = dot(d2, d2);
    double f = dot(d2, r);
    const double EPS = 1e-15;

    if (a <= EPS && e <= EPS) {
        s = t = 0.0;
        w = r;
        return dot(w, w);
    }
    if (a <= EPS) {
        s = 0.0;
        t = std::clamp(f / e, 0.0, 1.0);
    } else {
        double c = dot(d1, r);
        if (e <= EPS) {
            t = 0.0;
            s = std::clamp(-c / a, 0.0, 1.0);
        } else {
            double b = dot(d1, d2);
            double denom = a * e - b * b;
            if (denom > EPS) {
                s = std::clamp((b * f - c * e) / denom, 0.0, 1.0);
            } else {
                s = 0.0;
            }
            t = (b * s + f) / e;
            if (t < 0.0) {
                t = 0.0;
                s = std::clamp(-c / a, 0.0, 1.0);
            } else if (t > 1.0) {
                t = 1.0;
                s = std::clamp((b - c) / a, 0.0, 1.0);
            }
        }
    }
    w = (A + d1 * s) - (C + d2 * t);
    return dot(w, w);
}

struct SpatialGrid {
    double inv_cell;
    int table_mask;
    std::vector<int64_t> keys;
    std::vector<int> head;
    std::vector<int> next;
    std::vector<int> used_slots;

    void init(int N, double cell_size) {
        inv_cell = 1.0 / cell_size;
        int cap = 1;
        while (cap < N * 4) cap <<= 1;
        table_mask = cap - 1;
        keys.assign(cap, std::numeric_limits<int64_t>::min());
        head.assign(cap, -1);
        next.assign(N, -1);
        used_slots.clear();
        used_slots.reserve(N);
    }

    static inline int64_t pack_key(int gx, int gy, int gz) {
        return ((int64_t)(gx + 524288) << 40) | ((int64_t)(gy + 524288) << 20) | (int64_t)(gz + 524288);
    }

    static inline uint32_t hash_key(int64_t k) {
        uint64_t x = (uint64_t)k;
        x ^= x >> 33;
        x *= 0xff51afd7ed558ccdULL;
        x ^= x >> 33;
        x *= 0xc4ceb9fe1a85ec53ULL;
        x ^= x >> 33;
        return (uint32_t)x;
    }

    void rebuild(const std::vector<Vec3>& V, double cell_size) {
        int N = (int)V.size();
        if ((int)next.size() != N) {
            init(N, cell_size);
        } else {
            inv_cell = 1.0 / cell_size;
            for (int slot : used_slots) {
                keys[slot] = std::numeric_limits<int64_t>::min();
                head[slot] = -1;
            }
            used_slots.clear();
        }
        for (int i = 0; i < N; ++i) {
            int i1 = (i + 1 == N) ? 0 : (i + 1);
            double mx = 0.5 * (V[i].x + V[i1].x);
            double my = 0.5 * (V[i].y + V[i1].y);
            double mz = 0.5 * (V[i].z + V[i1].z);
            int gx = (int)std::floor(mx * inv_cell);
            int gy = (int)std::floor(my * inv_cell);
            int gz = (int)std::floor(mz * inv_cell);
            int64_t k = pack_key(gx, gy, gz);
            int slot = (int)(hash_key(k) & table_mask);
            while (head[slot] != -1 && keys[slot] != k) {
                slot = (slot + 1) & table_mask;
            }
            if (head[slot] == -1) {
                keys[slot] = k;
                used_slots.push_back(slot);
            }
            next[i] = head[slot];
            head[slot] = i;
        }
    }

    inline int find_head(int gx, int gy, int gz) const {
        int64_t k = pack_key(gx, gy, gz);
        int slot = (int)(hash_key(k) & table_mask);
        while (head[slot] != -1) {
            if (keys[slot] == k) return head[slot];
            slot = (slot + 1) & table_mask;
        }
        return -1;
    }
};

struct KnotMetrics {
    double length;
    double min_edge;
    double max_edge;
    double min_rad;
    double min_nonlocal_dist;
    double min_smooth_sep;
    double max_delta;
    double thickness_rawdon;
    double thickness_smooth;
    bool is_closed_braid;
    double min_dphi;
    int braid_index;
    int64_t writhe;
    int64_t c_sb;
    double min_cross_dz;
    double ratio_rawdon;
    double ratio_smooth;
    double ratio_wr;
};

void compute_edge_deltas(const std::vector<Vec3>& V, std::vector<double>& delta_edge, double& min_rad_out, double& max_delta_out) {
    int N = (int)V.size();
    std::vector<double> elen(N), delta_v(N, 0.0);
    for (int i = 0; i < N; ++i) {
        int i1 = (i + 1 == N) ? 0 : (i + 1);
        elen[i] = norm(V[i1] - V[i]);
    }
    double mr = 1e30, md = 0.0;
    for (int i = 0; i < N; ++i) {
        int im = (i == 0) ? (N - 1) : (i - 1);
        int ip = (i + 1 == N) ? 0 : (i + 1);
        Vec3 u = V[i] - V[im];
        Vec3 v = V[ip] - V[i];
        double a = elen[im], b = elen[i];
        if (a > 1e-12 && b > 1e-12) {
            double cth = std::clamp(dot(u, v) / (a * b), -1.0, 1.0);
            double tan_h = std::sqrt(std::max(0.0, (1.0 - cth) / std::max(1e-15, 1.0 + cth)));
            double t_leg = 0.5 * std::min(a, b);
            if (tan_h > 1e-12) {
                double R = t_leg / tan_h;
                if (R < mr) mr = R;
                double d_i = 0.5 * t_leg * tan_h;
                delta_v[i] = d_i;
                if (d_i > md) md = d_i;
            }
        }
    }
    delta_edge.resize(N);
    for (int i = 0; i < N; ++i) {
        int i1 = (i + 1 == N) ? 0 : (i + 1);
        delta_edge[i] = std::max(delta_v[i], delta_v[i1]);
    }
    min_rad_out = mr;
    max_delta_out = md;
}

KnotMetrics evaluate_metrics(const std::vector<Vec3>& V, int n_threads) {
    int N = (int)V.size();
    std::vector<double> elen(N), cum_len(N + 1, 0.0);
    double L = 0.0, min_e = 1e30, max_e = 0.0;
    bool is_braid = true;
    double min_dphi = 1e30;
    double sum_dphi = 0.0;

    for (int i = 0; i < N; ++i) {
        int i1 = (i + 1 == N) ? 0 : (i + 1);
        double l = norm(V[i1] - V[i]);
        elen[i] = l;
        L += l;
        cum_len[i + 1] = L;
        if (l < min_e) min_e = l;
        if (l > max_e) max_e = l;
        double cross_xy = V[i].x * V[i1].y - V[i].y * V[i1].x;
        double dot_xy = V[i].x * V[i1].x + V[i].y * V[i1].y;
        double dphi = std::atan2(cross_xy, dot_xy);
        if (dphi <= 0.0) is_braid = false;
        if (dphi < min_dphi) min_dphi = dphi;
        sum_dphi += dphi;
    }

    std::vector<double> delta_edge;
    double min_rad = 1e30, max_delta = 0.0;
    compute_edge_deltas(V, delta_edge, min_rad, max_delta);

    double search_r = 2.4 + 2.0 * max_delta;
    double cell = search_r + max_e;
    SpatialGrid grid;
    grid.rebuild(V, cell);

    double arc_cut = M_PI * std::min(1.0, min_rad);
    std::vector<double> t_min_nl(n_threads, 1e30);
    std::vector<double> t_min_sm(n_threads, 1e30);

    auto worker_dist = [&](int tid) {
        int start = (int)((int64_t)N * tid / n_threads);
        int end = (int)((int64_t)N * (tid + 1) / n_threads);
        double lnl = 1e30, lsm = 1e30;
        double inv_c = grid.inv_cell;
        for (int i = start; i < end; ++i) {
            int i1 = (i + 1 == N) ? 0 : (i + 1);
            double mx = 0.5 * (V[i].x + V[i1].x);
            double my = 0.5 * (V[i].y + V[i1].y);
            double mz = 0.5 * (V[i].z + V[i1].z);
            int gx = (int)std::floor(mx * inv_c);
            int gy = (int)std::floor(my * inv_c);
            int gz = (int)std::floor(mz * inv_c);

            for (int dx = -1; dx <= 1; ++dx)
            for (int dy = -1; dy <= 1; ++dy)
            for (int dz = -1; dz <= 1; ++dz) {
                for (int j = grid.find_head(gx + dx, gy + dy, gz + dz); j != -1; j = grid.next[j]) {
                    if (j <= i) continue;
                    int diff_idx = j - i;
                    if (diff_idx <= 1 || diff_idx >= N - 1) continue;
                    double arc1 = cum_len[j] - cum_len[i + 1];
                    double arc2 = L - (cum_len[j + 1] - cum_len[i]);
                    if (std::min(arc1, arc2) < arc_cut) continue;

                    int j1 = (j + 1 == N) ? 0 : (j + 1);
                    double dmx = mx - 0.5 * (V[j].x + V[j1].x);
                    double dmy = my - 0.5 * (V[j].y + V[j1].y);
                    double dmz = mz - 0.5 * (V[j].z + V[j1].z);
                    double rb = search_r + 0.5 * (elen[i] + elen[j]);
                    if (dmx * dmx + dmy * dmy + dmz * dmz > rb * rb) continue;

                    double s, t;
                    Vec3 w;
                    double d2 = seg_seg_closest(V[i], V[i1], V[j], V[j1], s, t, w);
                    if (d2 >= search_r * search_r) continue;
                    double d = std::sqrt(d2);
                    if (d < lnl) lnl = d;
                    double d_sm = d - delta_edge[i] - delta_edge[j];
                    if (d_sm < lsm) lsm = d_sm;
                }
            }
        }
        t_min_nl[tid] = lnl;
        t_min_sm[tid] = lsm;
    };

    std::vector<std::thread> threads;
    for (int t = 0; t < n_threads; ++t) threads.emplace_back(worker_dist, t);
    for (auto& th : threads) th.join();

    double min_nl = *std::min_element(t_min_nl.begin(), t_min_nl.end());
    double min_sm = *std::min_element(t_min_sm.begin(), t_min_sm.end());

    // Exact xy-projection crossing count
    double min_x = 1e30, max_x = -1e30, min_y = 1e30, max_y = -1e30;
    for (const auto& p : V) {
        if (p.x < min_x) min_x = p.x;
        if (p.x > max_x) max_x = p.x;
        if (p.y < min_y) min_y = p.y;
        if (p.y > max_y) max_y = p.y;
    }
    double c2 = std::max(max_e * 1.5, (max_x - min_x) / 140.0);
    int nx = std::max(1, (int)std::ceil((max_x - min_x) / c2) + 2);
    int ny = std::max(1, (int)std::ceil((max_y - min_y) / c2) + 2);
    std::vector<std::vector<int>> grid2d(nx * ny);
    for (int i = 0; i < N; ++i) {
        int i1 = (i + 1 == N) ? 0 : (i + 1);
        int x0 = std::clamp((int)std::floor((std::min(V[i].x, V[i1].x) - min_x) / c2), 0, nx - 1);
        int x1 = std::clamp((int)std::floor((std::max(V[i].x, V[i1].x) - min_x) / c2), 0, nx - 1);
        int y0 = std::clamp((int)std::floor((std::min(V[i].y, V[i1].y) - min_y) / c2), 0, ny - 1);
        int y1 = std::clamp((int)std::floor((std::max(V[i].y, V[i1].y) - min_y) / c2), 0, ny - 1);
        for (int gx = x0; gx <= x1; ++gx)
            for (int gy = y0; gy <= y1; ++gy)
                grid2d[gx * ny + gy].push_back(i);
    }

    std::vector<int64_t> t_wr(n_threads, 0);
    std::vector<double> t_dz(n_threads, 1e30);
    auto worker_wr = [&](int tid) {
        int start = (int)((int64_t)N * tid / n_threads);
        int end = (int)((int64_t)N * (tid + 1) / n_threads);
        int64_t lwr = 0;
        double ldz = 1e30;
        std::vector<int> seen(N, -1);
        for (int i = start; i < end; ++i) {
            int i1 = (i + 1 == N) ? 0 : (i + 1);
            double ax = V[i].x, ay = V[i].y, bx = V[i1].x, by = V[i1].y;
            double dx1 = bx - ax, dy1 = by - ay;
            int x0 = std::clamp((int)std::floor((std::min(ax, bx) - min_x) / c2), 0, nx - 1);
            int x1 = std::clamp((int)std::floor((std::max(ax, bx) - min_x) / c2), 0, nx - 1);
            int y0 = std::clamp((int)std::floor((std::min(ay, by) - min_y) / c2), 0, ny - 1);
            int y1 = std::clamp((int)std::floor((std::max(ay, by) - min_y) / c2), 0, ny - 1);
            for (int gx = x0; gx <= x1; ++gx)
            for (int gy = y0; gy <= y1; ++gy) {
                for (int j : grid2d[gx * ny + gy]) {
                    if (j <= i) continue;
                    int diff_idx = j - i;
                    if (diff_idx <= 1 || diff_idx >= N - 1) continue;
                    if (seen[j] == i) continue;
                    seen[j] = i;
                    int j1 = (j + 1 == N) ? 0 : (j + 1);
                    double cx = V[j].x, cy = V[j].y, dx = V[j1].x, dy = V[j1].y;
                    if (std::max(ax, bx) < std::min(cx, dx) || std::max(cx, dx) < std::min(ax, bx)) continue;
                    if (std::max(ay, by) < std::min(cy, dy) || std::max(cy, dy) < std::min(ay, by)) continue;
                    double dx2 = dx - cx, dy2 = dy - cy;
                    double det = dx1 * dy2 - dy1 * dx2;
                    if (std::abs(det) < 1e-14) continue;
                    double rx = cx - ax, ry = cy - ay;
                    double s = (rx * dy2 - ry * dx2) / det;
                    double t = (rx * dy1 - ry * dx1) / det;
                    if (s > 0.0 && s < 1.0 && t > 0.0 && t < 1.0) {
                        double zi = V[i].z + s * (V[i1].z - V[i].z);
                        double zj = V[j].z + t * (V[j1].z - V[j].z);
                        double dz = zi - zj;
                        if (std::abs(dz) < ldz) ldz = std::abs(dz);
                        lwr += (dz * det > 0.0) ? 1 : -1;
                    }
                }
            }
        }
        t_wr[tid] = lwr;
        t_dz[tid] = ldz;
    };

    threads.clear();
    for (int t = 0; t < n_threads; ++t) threads.emplace_back(worker_wr, t);
    for (auto& th : threads) th.join();

    int64_t wr = 0;
    double min_dz = 1e30;
    for (int t = 0; t < n_threads; ++t) {
        wr += t_wr[t];
        if (t_dz[t] < min_dz) min_dz = t_dz[t];
    }

    int braid_idx = (int)std::llround(sum_dphi / (2.0 * M_PI));
    int64_t c_sb = std::llabs(wr) - braid_idx + 2;
    double tau_rawdon = std::min(min_rad, 0.5 * min_nl);
    double tau_smooth = std::min(min_rad, 0.5 * min_sm);
    double r_rawdon = (c_sb > 0 && tau_rawdon > 0) ? (L / tau_rawdon) / std::pow((double)c_sb, 0.75) : 1e9;
    double r_smooth = (c_sb > 0 && tau_smooth > 0) ? (L / tau_smooth) / std::pow((double)c_sb, 0.75) : 1e9;
    double r_wr = (wr != 0 && tau_rawdon > 0) ? (L / tau_rawdon) / std::pow((double)std::llabs(wr), 0.75) : 1e9;

    return {L, min_e, max_e, min_rad, min_nl, min_sm, max_delta, tau_rawdon, tau_smooth,
            is_braid, min_dphi, braid_idx, wr, c_sb, min_dz, r_rawdon, r_smooth, r_wr};
}

std::vector<Vec3> subdivide_smooth(const std::vector<Vec3>& V) {
    int N = (int)V.size();
    std::vector<Vec3> out(2 * N);
    for (int i = 0; i < N; ++i) {
        int im1 = (i == 0) ? (N - 1) : (i - 1);
        int ip1 = (i + 1 == N) ? 0 : (i + 1);
        int ip2 = (ip1 + 1 == N) ? 0 : (ip1 + 1);
        out[2 * i] = V[i];
        out[2 * i + 1] = (V[i] + V[ip1]) * (9.0 / 16.0) - (V[im1] + V[ip2]) * (1.0 / 16.0);
    }
    return out;
}

void redistribute_equal_arc(std::vector<Vec3>& V) {
    int N = (int)V.size();
    std::vector<double> cum(N + 1, 0.0);
    for (int i = 0; i < N; ++i) {
        int i1 = (i + 1 == N) ? 0 : (i + 1);
        cum[i + 1] = cum[i] + norm(V[i1] - V[i]);
    }
    double L = cum[N];
    std::vector<Vec3> out(N);
    int k = 0;
    for (int i = 0; i < N; ++i) {
        double target = L * i / N;
        while (k + 1 < N && cum[k + 1] < target) k++;
        double seg = cum[k + 1] - cum[k];
        double f = (seg > 1e-15) ? ((target - cum[k]) / seg) : 0.0;
        int k1 = (k + 1 == N) ? 0 : (k + 1);
        out[i] = V[k] * (1.0 - f) + V[k1] * f;
    }
    V.swap(out);
}

struct PairContact {
    int i, j;
};

struct StageCfg {
    int outer_iters = 400;
    int proj_sweeps = 18;
    double step_len = 0.04;
    double shrink_rate = 0.0;
    double momentum = 0.65;
    double eq_weight = 0.35;
    double d_target = 2.001;
    double R_target = 1.01;
    bool compensate_delta = false;
    int n_threads = 12;
    int print_every = 50;
};

void run_xpbd_stage(std::vector<Vec3>& V, const StageCfg& cfg, const std::string& label, int64_t c_sb_ref) {
    int N = (int)V.size();
    std::vector<Vec3> V_prev = V;
    std::vector<Vec3> V_old(N);
    std::vector<double> elen(N), cum_len(N + 1, 0.0), delta_edge(N, 0.0);
    std::vector<std::vector<Vec3>> t_dx(cfg.n_threads, std::vector<Vec3>(N));
    std::vector<std::vector<int>> t_cnt(cfg.n_threads, std::vector<int>(N));
    std::vector<std::vector<PairContact>> t_pairs(cfg.n_threads);
    std::vector<Vec3> rdx(N);
    std::vector<int> rcnt(N);
    SpatialGrid grid;

    double skin = 0.30;
    double arc_cut = 3.05;
    double prev_min_eff = 2.0;

    for (int iter = 1; iter <= cfg.outer_iters; ++iter) {
        double L = 0.0, max_e = 0.0;
        for (int i = 0; i < N; ++i) {
            int i1 = (i + 1 == N) ? 0 : (i + 1);
            double l = norm(V[i1] - V[i]);
            elen[i] = l;
            L += l;
            cum_len[i + 1] = L;
            if (l > max_e) max_e = l;
        }
        double mean_e = L / N;

        if (cfg.compensate_delta && (iter == 1 || iter % 15 == 0)) {
            double mr_tmp, md_tmp;
            compute_edge_deltas(V, delta_edge, mr_tmp, md_tmp);
        }

        // 1. Safe anti-tunneling step: throttle shrink & momentum whenever min_eff < 1.92!
        V_old = V;
        double safe_frac = std::clamp((prev_min_eff - 1.80) / 0.14, 0.0, 1.0);
        double beta = (iter == 1) ? 0.0 : (cfg.momentum * safe_frac);
        double eff_shrink = cfg.shrink_rate * safe_frac;
        double scale_glob = 1.0 - eff_shrink;
        double len_gain = (cfg.step_len * (0.25 + 0.75 * safe_frac)) / std::max(0.05, mean_e);
        double max_move = 0.14;

        for (int i = 0; i < N; ++i) {
            int im = (i == 0) ? (N - 1) : (i - 1);
            int ip = (i + 1 == N) ? 0 : (i + 1);
            Vec3 e_prev = V_old[i] - V_old[im];
            Vec3 e_next = V_old[ip] - V_old[i];
            double lp = elen[im], ln = elen[i];
            Vec3 up = (lp > 1e-12) ? (e_prev * (1.0 / lp)) : Vec3();
            Vec3 un = (ln > 1e-12) ? (e_next * (1.0 / ln)) : Vec3();
            Vec3 g_len = (un - up) * len_gain;
            Vec3 t_hat = (un + up) * 0.5;
            double tn = norm(t_hat);
            Vec3 g_eq = (tn > 1e-12) ? (t_hat * (cfg.eq_weight * (ln - lp) / tn)) : Vec3();
            Vec3 mom = (V_old[i] - V_prev[i]) * beta;
            Vec3 g_shr = V_old[i] * (scale_glob - 1.0);

            Vec3 disp = mom + g_len + g_eq + g_shr;
            double dlen = norm(disp);
            if (dlen > max_move) disp = disp * (max_move / dlen);
            V[i] = V_old[i] + disp;
        }
        V_prev.swap(V_old);

        // 2. Build candidate contact pair list once per outer iter
        double max_d_pad = cfg.compensate_delta ? 0.04 : 0.0;
        double query_r = cfg.d_target + max_d_pad + skin;
        double cell = query_r + max_e * 1.25;
        grid.rebuild(V, cell);

        auto worker_build = [&](int tid) {
            auto& plist = t_pairs[tid];
            plist.clear();
            int start = (int)((int64_t)N * tid / cfg.n_threads);
            int end = (int)((int64_t)N * (tid + 1) / cfg.n_threads);
            double inv_c = grid.inv_cell;

            for (int i = start; i < end; ++i) {
                int i1 = (i + 1 == N) ? 0 : (i + 1);
                double mx = 0.5 * (V[i].x + V[i1].x);
                double my = 0.5 * (V[i].y + V[i1].y);
                double mz = 0.5 * (V[i].z + V[i1].z);
                int gx = (int)std::floor(mx * inv_c);
                int gy = (int)std::floor(my * inv_c);
                int gz = (int)std::floor(mz * inv_c);

                for (int dx = -1; dx <= 1; ++dx)
                for (int dy = -1; dy <= 1; ++dy)
                for (int dz = -1; dz <= 1; ++dz) {
                    for (int j = grid.find_head(gx + dx, gy + dy, gz + dz); j != -1; j = grid.next[j]) {
                        if (j <= i) continue;
                        int diff_idx = j - i;
                        if (diff_idx <= 2 || diff_idx >= N - 2) continue;
                        double arc1 = cum_len[j] - cum_len[i + 1];
                        double arc2 = L - (cum_len[j + 1] - cum_len[i]);
                        if (std::min(arc1, arc2) < arc_cut) continue;

                        int j1 = (j + 1 == N) ? 0 : (j + 1);
                        double dmx = mx - 0.5 * (V[j].x + V[j1].x);
                        double dmy = my - 0.5 * (V[j].y + V[j1].y);
                        double dmz = mz - 0.5 * (V[j].z + V[j1].z);
                        double rb = query_r + 0.55 * (elen[i] + elen[j]);
                        if (dmx * dmx + dmy * dmy + dmz * dmz > rb * rb) continue;
                        plist.push_back({i, j});
                    }
                }
            }
        };

        std::vector<std::thread> threads;
        for (int t = 0; t < cfg.n_threads; ++t) threads.emplace_back(worker_build, t);
        for (auto& th : threads) th.join();

        // 3. Multi-sweep parallel Jacobi-SOR XPBD projection
        double last_min_eff = 1e30;
        int last_active = 0;
        double d0_base = cfg.d_target;
        double r2_4 = 4.0 * cfg.R_target * cfg.R_target;
        bool comp_del = cfg.compensate_delta;

        for (int sw = 0; sw < cfg.proj_sweeps; ++sw) {
            std::vector<double> th_md(cfg.n_threads, 1e30);
            std::vector<int> th_act(cfg.n_threads, 0);

            auto worker_proj = [&](int tid) {
                auto& dx = t_dx[tid];
                auto& cnt = t_cnt[tid];
                std::fill(dx.begin(), dx.end(), Vec3(0, 0, 0));
                std::fill(cnt.begin(), cnt.end(), 0);
                double lmd = 1e30;
                int lact = 0;

                for (const auto& pc : t_pairs[tid]) {
                    int i = pc.i, j = pc.j;
                    int i1 = (i + 1 == N) ? 0 : (i + 1);
                    int j1 = (j + 1 == N) ? 0 : (j + 1);
                    double d0 = comp_del ? (d0_base + delta_edge[i] + delta_edge[j]) : d0_base;
                    double s, t;
                    Vec3 w;
                    double d2 = seg_seg_closest(V[i], V[i1], V[j], V[j1], s, t, w);
                    if (d2 >= d0 * d0) continue;
                    double d = std::sqrt(d2);
                    double d_eff = comp_del ? (d - delta_edge[i] - delta_edge[j]) : d;
                    if (d_eff < lmd) lmd = d_eff;
                    lact++;
                    if (d < 1e-12) continue;

                    double pen = d0 - d;
                    double w0 = 1.0 - s, w1 = s, w2 = 1.0 - t, w3 = t;
                    double denom = w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3;
                    Vec3 push = w * (pen / (d * denom));
                    dx[i]  += push * w0; cnt[i]++;
                    dx[i1] += push * w1; cnt[i1]++;
                    dx[j]  -= push * w2; cnt[j]++;
                    dx[j1] -= push * w3; cnt[j1]++;
                }
                th_md[tid] = lmd;
                th_act[tid] = lact;
            };

            threads.clear();
            for (int t = 0; t < cfg.n_threads; ++t) threads.emplace_back(worker_proj, t);
            for (auto& th : threads) th.join();

            last_min_eff = *std::min_element(th_md.begin(), th_md.end());
            last_active = 0;
            for (int a : th_act) last_active += a;

            // Parallel reduction of contact pushes
            const double omega = 1.25;
            auto worker_reduce = [&](int tid) {
                int start = (int)((int64_t)N * tid / cfg.n_threads);
                int end = (int)((int64_t)N * (tid + 1) / cfg.n_threads);
                for (int i = start; i < end; ++i) {
                    Vec3 sum_d(0, 0, 0);
                    int sum_c = 0;
                    for (int t = 0; t < cfg.n_threads; ++t) {
                        sum_d += t_dx[t][i];
                        sum_c += t_cnt[t][i];
                    }
                    if (sum_c > 0) V[i] += sum_d * (omega / (double)sum_c);
                }
            };
            threads.clear();
            for (int t = 0; t < cfg.n_threads; ++t) threads.emplace_back(worker_reduce, t);
            for (auto& th : threads) th.join();

            // Fast algebraic minrad + braid projection (zero acos/tan!)
            int r_viol = 0;
            for (int rpass = 0; rpass < 2; ++rpass) {
                std::fill(rdx.begin(), rdx.end(), Vec3(0, 0, 0));
                std::fill(rcnt.begin(), rcnt.end(), 0);
                r_viol = 0;
                for (int i = 0; i < N; ++i) {
                    int im = (i == 0) ? (N - 1) : (i - 1);
                    int ip = (i + 1 == N) ? 0 : (i + 1);
                    Vec3 u = V[i] - V[im];
                    Vec3 v = V[ip] - V[i];
                    double a = norm(u), b = norm(v);
                    if (a > 1e-12 && b > 1e-12) {
                        double cth = dot(u, v) / (a * b);
                        double m_len = std::min(a, b);
                        double c_min = (r2_4 - m_len * m_len) / (r2_4 + m_len * m_len);
                        if (cth < c_min) {
                            r_viol++;
                            Vec3 uh = u * (1.0 / a), vh = v * (1.0 / b);
                            Vec3 gu = (vh - uh * cth) * (1.0 / a);
                            Vec3 gv = (uh - vh * cth) * (1.0 / b);
                            Vec3 gm = gu * (-1.0);
                            Vec3 gi = gu - gv;
                            Vec3 gp = gv;
                            double g2 = norm2(gm) + norm2(gi) + norm2(gp);
                            if (g2 > 1e-15) {
                                double lam = (c_min - cth) / g2;
                                rdx[im] += gm * lam; rcnt[im]++;
                                rdx[i]  += gi * lam; rcnt[i]++;
                                rdx[ip] += gp * lam; rcnt[ip]++;
                            }
                        }
                    }
                    double cxy = V[i].x * V[ip].y - V[i].y * V[ip].x;
                    double target_cxy = 0.03 * b;
                    if (cxy < target_cxy) {
                        r_viol++;
                        Vec3 gi(V[ip].y, -V[ip].x, 0.0);
                        Vec3 gp(-V[i].y, V[i].x, 0.0);
                        double g2 = norm2(gi) + norm2(gp);
                        if (g2 > 1e-12) {
                            double lam = (target_cxy - cxy) / g2;
                            rdx[i]  += gi * lam; rcnt[i]++;
                            rdx[ip] += gp * lam; rcnt[ip]++;
                        }
                    }
                }
                if (r_viol == 0) break;
                for (int i = 0; i < N; ++i) {
                    if (rcnt[i] > 0) V[i] += rdx[i] * (0.90 / (double)rcnt[i]);
                }
            }
            if (last_active == 0 && r_viol == 0) break;
        }
        prev_min_eff = (last_min_eff < 1e10) ? last_min_eff : 2.05;

        if (iter % 100 == 0) {
            Vec3 cm(0, 0, 0);
            for (const auto& p : V) cm += p;
            cm = cm * (1.0 / (double)N);
            bool safe = true;
            for (int i = 0; i < N; ++i) {
                int ip = (i + 1 == N) ? 0 : (i + 1);
                double x0 = V[i].x - cm.x, y0 = V[i].y - cm.y;
                double x1 = V[ip].x - cm.x, y1 = V[ip].y - cm.y;
                if (x0 * y1 - y0 * x1 <= 0.01 * elen[i]) { safe = false; break; }
            }
            if (safe) {
                for (auto& p : V) p -= cm;
                for (auto& p : V_prev) p -= cm;
            }
        }

        if (iter == 1 || iter % cfg.print_every == 0 || iter == cfg.outer_iters) {
            double L_now = 0.0;
            for (int i = 0; i < N; ++i) L_now += norm(V[(i + 1) % N] - V[i]);
            double tau_est = (last_min_eff < 1e10) ? (0.5 * last_min_eff) : 1.0;
            double ratio_est = (c_sb_ref > 0 && tau_est > 0.1)
                                   ? (L_now / tau_est) / std::pow((double)c_sb_ref, 0.75)
                                   : 0.0;
            std::printf("[%s] iter=%4d L=%9.2f min_eff=%.5f act=%7d est_ratio=%.5f\n",
                        label.c_str(), iter, L_now, std::min(last_min_eff, 9.99999),
                        last_active, ratio_est);
            std::fflush(stdout);
        }
    }
}

void save_xyz(const std::string& path, const std::vector<Vec3>& V) {
    std::ofstream out(path);
    out << std::fixed << std::setprecision(9);
    for (const auto& p : V) out << p.x << " " << p.y << " " << p.z << "\n";
}

std::vector<Vec3> load_xyz(const std::string& path) {
    std::ifstream in(path);
    std::vector<Vec3> V;
    double x, y, z;
    while (in >> x >> y >> z) V.emplace_back(x, y, z);
    return V;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::cerr << "Usage: " << argv[0]
                  << " <input.xyz> <output.xyz> [--iters N] [--subdiv K] [--threads T] [--resume] [--breathe]\n";
        return 1;
    }
    std::string in_path = argv[1];
    std::string out_path = argv[2];
    int base_iters = 700;
    int subdivs = 0;
    int n_threads = (int)std::thread::hardware_concurrency();
    if (n_threads <= 0) n_threads = 8;
    bool resume = false;
    bool breathe = false;

    for (int a = 3; a < argc; ++a) {
        std::string s = argv[a];
        if (s == "--iters" && a + 1 < argc) base_iters = std::atoi(argv[++a]);
        else if (s == "--subdiv" && a + 1 < argc) subdivs = std::atoi(argv[++a]);
        else if (s == "--threads" && a + 1 < argc) n_threads = std::atoi(argv[++a]);
        else if (s == "--resume") resume = true;
        else if (s == "--breathe") breathe = true;
    }

    auto V = load_xyz(in_path);
    std::printf("Loaded %zu vertices from %s (%d threads, resume=%d, breathe=%d)\n",
                V.size(), in_path.c_str(), n_threads, (int)resume, (int)breathe);

    auto print_metrics = [&](const char* tag) {
        auto m = evaluate_metrics(V, n_threads);
        std::printf("=== %s ===\n", tag);
        std::printf("  N=%zu  L=%.4f  edge=[%.4f, %.4f]  minrad=%.5f  max_delta=%.5f\n",
                    V.size(), m.length, m.min_edge, m.max_edge, m.min_rad, m.max_delta);
        std::printf("  min_nl=%.6f  min_sm=%.6f  tau_rawdon=%.6f  tau_smooth=%.6f\n",
                    m.min_nonlocal_dist, m.min_smooth_sep, m.thickness_rawdon, m.thickness_smooth);
        std::printf("  braid=%s (min_dphi=%.5f)  n=%d  wr=%lld  C_SB=%lld  min_dz=%.4f\n",
                    m.is_closed_braid ? "YES" : "NO", m.min_dphi, m.braid_index,
                    (long long)m.writhe, (long long)m.c_sb, m.min_cross_dz);
        std::printf("  Rawdon/C_SB^(3/4)=%.6f | SmoothC11/C_SB^(3/4)=%.6f | Rawdon/|wr|^(3/4)=%.6f\n",
                    m.ratio_rawdon, m.ratio_smooth, m.ratio_wr);
        std::fflush(stdout);
        return m;
    };

    auto m0 = print_metrics("INITIAL");
    int64_t c_sb_ref = m0.c_sb;

    StageCfg c;
    c.n_threads = n_threads;

    if (!resume) {
        c.outer_iters = 35; c.proj_sweeps = 20;
        c.step_len = 0.0; c.shrink_rate = 0.0; c.momentum = 0.0; c.eq_weight = 0.20;
        c.d_target = 2.02; c.R_target = 1.05; c.compensate_delta = false; c.print_every = 35;
        run_xpbd_stage(V, c, "S0-UNOVERLP", c_sb_ref);

        c.outer_iters = std::max(300, base_iters / 2); c.proj_sweeps = 16;
        c.step_len = 0.055; c.shrink_rate = 0.0020; c.momentum = 0.58; c.eq_weight = 0.35;
        c.d_target = 2.008; c.R_target = 1.03; c.print_every = std::max(50, c.outer_iters / 5);
        run_xpbd_stage(V, c, "S1-COLLAPSE", c_sb_ref);
        redistribute_equal_arc(V);
    }

    c.outer_iters = base_iters * 2; c.proj_sweeps = 20;
    c.step_len = 0.036; c.shrink_rate = 0.0001; c.momentum = 0.68; c.eq_weight = 0.35;
    c.d_target = 2.002; c.R_target = 1.015; c.compensate_delta = false; c.print_every = std::max(50, c.outer_iters / 8);
    run_xpbd_stage(V, c, "S2-PACK    ", c_sb_ref);
    redistribute_equal_arc(V);

    if (breathe) {
        // Annealing breathe pulse: expand 1.5%, relax voids, re-pack!
        for (auto& p : V) p = p * 1.015;
        c.outer_iters = base_iters / 2; c.proj_sweeps = 18;
        c.step_len = 0.045; c.shrink_rate = 0.0002; c.momentum = 0.65; c.eq_weight = 0.35;
        c.d_target = 2.002; c.R_target = 1.015; c.print_every = std::max(25, base_iters / 6);
        run_xpbd_stage(V, c, "S2B-BREATHE", c_sb_ref);
        redistribute_equal_arc(V);
    }

    c.outer_iters = base_iters; c.proj_sweeps = 26;
    c.step_len = 0.012; c.shrink_rate = 0.0; c.momentum = 0.55; c.eq_weight = 0.30;
    c.d_target = 2.0006; c.R_target = 1.008; c.compensate_delta = (subdivs == 0);
    c.print_every = std::max(25, base_iters / 6);
    run_xpbd_stage(V, c, "S3-TIGHT   ", c_sb_ref);

    c.outer_iters = base_iters / 2; c.proj_sweeps = 42;
    c.step_len = 0.003; c.shrink_rate = 0.0; c.momentum = 0.35; c.eq_weight = 0.25;
    c.d_target = 2.0002; c.R_target = 1.005; c.compensate_delta = (subdivs == 0);
    c.print_every = std::max(25, base_iters / 6);
    run_xpbd_stage(V, c, "S4-POLISH  ", c_sb_ref);

    print_metrics("AFTER L0");
    save_xyz(out_path, V);

    for (int sd = 1; sd <= subdivs; ++sd) {
        V = subdivide_smooth(V);
        redistribute_equal_arc(V);
        std::printf("\n--- Subdivided 2x to N=%zu vertices ---\n", V.size());
        bool is_last = (sd == subdivs);
        int sd_it = std::max(150, base_iters / (sd == 1 ? 2 : 3));

        c.outer_iters = sd_it; c.proj_sweeps = 26;
        c.step_len = (sd == 1) ? 0.006 : 0.003; c.shrink_rate = 0.0; c.momentum = 0.50; c.eq_weight = 0.35;
        c.d_target = 2.0004; c.R_target = 1.006; c.compensate_delta = is_last;
        c.print_every = std::max(25, sd_it / 5);
        run_xpbd_stage(V, c, "SD" + std::to_string(sd) + "-TIGHT", c_sb_ref);

        c.outer_iters = sd_it; c.proj_sweeps = 50;
        c.step_len = 0.0012; c.shrink_rate = 0.0; c.momentum = 0.25; c.eq_weight = 0.25;
        c.d_target = 2.0001; c.R_target = 1.004; c.compensate_delta = is_last;
        c.print_every = std::max(25, sd_it / 5);
        run_xpbd_stage(V, c, "SD" + std::to_string(sd) + "-POL  ", c_sb_ref);
        print_metrics(("AFTER SD" + std::to_string(sd)).c_str());
        save_xyz(out_path, V);
    }

    auto m_fin = evaluate_metrics(V, n_threads);
    double tau_ref = (m_fin.thickness_smooth > 0.1) ? m_fin.thickness_smooth : m_fin.thickness_rawdon;
    if (tau_ref > 0.1) {
        double sc = 1.000002 / tau_ref;
        for (auto& p : V) p = p * sc;
    }
    print_metrics("FINAL RESCALED (SMOOTH C11 >= 1)");
    save_xyz(out_path, V);
    std::printf("Saved optimized knot (%zu vertices) to %s\n", V.size(), out_path.c_str());
    return 0;
}
