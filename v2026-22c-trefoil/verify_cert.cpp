#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
// Unconditional runtime check (never stripped by -DNDEBUG)
#define verify_require(cond) do { if (!(cond)) { std::fprintf(stderr, "VERIFICATION CHECK FAILED at %s:%d: %s\n", __FILE__, __LINE__, #cond); std::exit(2); } } while (0)
#include <vector>
#include <algorithm>
#include <chrono>
#include <atomic>
#ifdef _OPENMP
#include <omp.h>
#endif

// ============================================================================
// Compiler-independent, thread-safe, IEEE-754 outward-rounded interval arithmetic.
// Under IEEE-754 default FE_TONEAREST, every basic op (+,-,*,/,sqrt) has error
// <= 0.5 ulp <= 2^-53 |r| + 2^-1075. Inflating by (4*2^-53 |r| + 2^-950)
// strictly encloses the exact real result even after rounding of the inflation.
// ============================================================================
static constexpr double EPS_REL = 4.4408920985006262e-16; // 2^-51 = 4 * 2^-53
static constexpr double EPS_ABS = 1e-285;                 // >> 2^-1075

static inline double r_down(double x) {
    return x - (std::fabs(x) * EPS_REL + EPS_ABS);
}
static inline double r_up(double x) {
    return x + (std::fabs(x) * EPS_REL + EPS_ABS);
}

struct Iv {
    double lo, hi;
    Iv() : lo(0), hi(0) {}
    explicit Iv(double x) : lo(x), hi(x) {}
    Iv(double l, double h) : lo(l), hi(h) {}
    double mid() const { return 0.5 * (lo + hi); }
    double rad() const {
        double m = mid();
        return std::max(r_up(hi - m), r_up(m - lo));
    }
    bool contains_zero() const { return lo <= 0.0 && hi >= 0.0; }
    bool valid() const { return std::isfinite(lo) && std::isfinite(hi) && lo <= hi; }
};

static inline Iv operator+(const Iv& a, const Iv& b) { return {r_down(a.lo + b.lo), r_up(a.hi + b.hi)}; }
static inline Iv operator-(const Iv& a, const Iv& b) { return {r_down(a.lo - b.hi), r_up(a.hi - b.lo)}; }
static inline Iv operator-(const Iv& a) { return {-a.hi, -a.lo}; }

static inline Iv operator*(const Iv& a, const Iv& b) {
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    double mn = std::min(std::min(p1, p2), std::min(p3, p4));
    double mx = std::max(std::max(p1, p2), std::max(p3, p4));
    return {r_down(mn), r_up(mx)};
}

static inline Iv sqr(const Iv& a) {
    if (a.lo <= 0.0 && a.hi >= 0.0) {
        double mx = std::max(a.lo * a.lo, a.hi * a.hi);
        return {0.0, r_up(mx)};
    }
    double p1 = a.lo * a.lo, p2 = a.hi * a.hi;
    return {std::max(0.0, r_down(std::min(p1, p2))), r_up(std::max(p1, p2))};
}

static inline Iv operator/(const Iv& a, const Iv& b) {
    verify_require(b.lo > 0.0 || b.hi < 0.0);
    double q1 = a.lo / b.lo, q2 = a.lo / b.hi, q3 = a.hi / b.lo, q4 = a.hi / b.hi;
    double mn = std::min(std::min(q1, q2), std::min(q3, q4));
    double mx = std::max(std::max(q1, q2), std::max(q3, q4));
    return {r_down(mn), r_up(mx)};
}

static inline Iv isqrt(const Iv& a) {
    verify_require(a.lo >= 0.0);
    double l = (a.lo <= 0.0) ? 0.0 : std::max(0.0, r_down(std::sqrt(a.lo)));
    double h = r_up(std::sqrt(a.hi));
    return {l, h};
}

struct Vec3I {
    Iv x, y, z;
};

static inline Vec3I operator+(const Vec3I& a, const Vec3I& b) { return {a.x+b.x, a.y+b.y, a.z+b.z}; }
static inline Vec3I operator-(const Vec3I& a, const Vec3I& b) { return {a.x-b.x, a.y-b.y, a.z-b.z}; }
static inline Vec3I operator*(const Iv& s, const Vec3I& a) { return {s*a.x, s*a.y, s*a.z}; }
static inline Iv dot(const Vec3I& a, const Vec3I& b) { return a.x*b.x + a.y*b.y + a.z*b.z; }
static inline Iv norm2(const Vec3I& a) { return sqr(a.x) + sqr(a.y) + sqr(a.z); }
static inline Vec3I cross(const Vec3I& a, const Vec3I& b) {
    return {a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x};
}

struct Mat3I {
    Iv m[3][3];
    Vec3I apply(const Vec3I& v) const {
        return {
            m[0][0]*v.x + m[0][1]*v.y + m[0][2]*v.z,
            m[1][0]*v.x + m[1][1]*v.y + m[1][2]*v.z,
            m[2][0]*v.x + m[2][1]*v.y + m[2][2]*v.z
        };
    }
};

static Mat3I matmul(const Mat3I& A, const Mat3I& B) {
    Mat3I C;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) {
            Iv s(0.0);
            for (int k = 0; k < 3; ++k) s = s + A.m[i][k] * B.m[k][j];
            C.m[i][j] = s;
        }
    return C;
}

// Monomial representation of a cubic segment: P(u) = c0 + c1*u + c2*u^2 + c3*u^3
struct CubicSegI {
    Vec3I c0, c1, c2, c3; // exact interval enclosures of coefficients

    // Exact evaluation at a point (or interval) u using Horner's rule
    Vec3I eval_p(const Iv& u) const { return c0 + u*(c1 + u*(c2 + u*c3)); }
    Vec3I eval_v(const Iv& u) const { return c1 + u*(Iv(2.0)*c2 + u*(Iv(3.0)*c3)); }
    Vec3I eval_a(const Iv& u) const { return Iv(2.0)*c2 + u*(Iv(6.0)*c3); }
    Vec3I eval_j() const { return Iv(6.0)*c3; }

    // Tight Taylor-centered enclosure on interval I = [lo, hi]
    void eval_centered(const Iv& I, Vec3I& p_enc, Vec3I& v_enc, Vec3I& a_enc) const {
        Iv uc(I.mid());
        double r = I.rad();
        Iv h(-r, r);
        Iv h2 = sqr(h);
        Iv h3 = h * h2;
        Vec3I pc = eval_p(uc);
        Vec3I vc = eval_v(uc);
        Vec3I ac = eval_a(uc);
        Vec3I jc = eval_j();
        Iv inv6 = Iv(1.0) / Iv(6.0);
        p_enc = pc + h * vc + (Iv(0.5) * h2) * ac + (inv6 * h3) * jc;
        v_enc = vc + h * ac + (Iv(0.5) * h2) * jc;
        a_enc = ac + h * jc;
    }
};

struct CertifiedCurve {
    int K;
    Iv S3;          // exact enclosure of sqrt(3)/2
    Iv PI_IV;       // exact enclosure of pi
    Mat3I Q[6];     // D3 symmetry group in SO(3)
    std::vector<CubicSegI> segs;          // K segments in copy 0
    std::vector<CubicSegI> all_segs[6];   // 6 copies, each K segments
    // Certified cumulative arclength along fundamental domain [0, K]:
    // s_knot_lo[m] <= exact arclength from t=0 to knot m <= s_knot_hi[m]
    std::vector<Iv> s_knot;
    Iv L_fund; // exact arclength of [0, K]
    Iv L_tot;  // 6 * L_fund

    // Fine arclength lookup table per segment (N_tab subintervals per segment)
    int N_tab = 64;
    std::vector<Iv> s_tab; // size K * N_tab + 1

    void load(const char* path) {
        // Certify sqrt(3)/2 and pi
        S3 = isqrt(Iv(3.0)) * Iv(0.5);
        verify_require((Iv(4.0) * sqr(S3)).lo <= 3.0 && (Iv(4.0) * sqr(S3)).hi >= 3.0);
        PI_IV = Iv(3.1415926535897931, 3.1415926535897936);

        Mat3I I_m;
        for (int i=0;i<3;++i) for (int j=0;j<3;++j) I_m.m[i][j] = Iv(i==j ? 1.0 : 0.0);
        Mat3I R_m;
        R_m.m[0][0] = Iv(-0.5); R_m.m[0][1] = S3;       R_m.m[0][2] = Iv(0.0);
        R_m.m[1][0] = -S3;      R_m.m[1][1] = Iv(-0.5); R_m.m[1][2] = Iv(0.0);
        R_m.m[2][0] = Iv(0.0);  R_m.m[2][1] = Iv(0.0);  R_m.m[2][2] = Iv(1.0);
        Mat3I F_m;
        for (int i=0;i<3;++i) for (int j=0;j<3;++j) F_m.m[i][j] = Iv(0.0);
        F_m.m[0][0] = Iv(1.0); F_m.m[1][1] = Iv(-1.0); F_m.m[2][2] = Iv(-1.0);
        Mat3I R2_m = matmul(R_m, R_m);

        Q[0] = I_m;
        Q[1] = matmul(R_m, F_m);
        Q[2] = R_m;
        Q[3] = matmul(R2_m, F_m);
        Q[4] = R2_m;
        Q[5] = F_m;

        FILE* fp = fopen(path, "r");
        verify_require(fp != nullptr);
        verify_require(fscanf(fp, "%d", &K) == 1);
        std::vector<double> x(8 * K);
        for (int i = 0; i < 8 * K; ++i) verify_require(fscanf(fp, "%lf", &x[i]) == 1);
        fclose(fp);

        Vec3I e_r   = {Iv(-0.5), S3, Iv(0.0)};
        Vec3I e_phi = {-S3, Iv(-0.5), Iv(0.0)};
        Vec3I e_z   = {Iv(0.0), Iv(0.0), Iv(1.0)};

        std::vector<Vec3I> Pk(K + 1), Tk(K + 1), Tu(K + 1);
        Pk[0] = {Iv(x[0]), Iv(0.0), Iv(0.0)};
        Tk[0] = {Iv(0.0), Iv(x[1]), Iv(x[2])};
        for (int m = 1; m < K; ++m) {
            int off = 3 + 6 * (m - 1);
            Pk[m] = {Iv(x[off]), Iv(x[off+1]), Iv(x[off+2])};
            Tk[m] = {Iv(x[off+3]), Iv(x[off+4]), Iv(x[off+5])};
        }
        int offK = 6 * K - 3;
        Pk[K] = Iv(x[offK]) * e_r;
        Tk[K] = Iv(x[offK+1]) * e_phi + Iv(x[offK+2]) * e_z;

        for (int m = 0; m <= K; ++m) {
            Iv n2 = norm2(Tk[m]);
            verify_require(n2.lo > 0.0);
            Iv inv_n = Iv(1.0) / isqrt(n2);
            Tu[m] = inv_n * Tk[m];
        }

        int offC = 6 * K;
        segs.resize(K);
        for (int m = 0; m < K; ++m) {
            double c0d = x[offC + 2*m], c1d = x[offC + 2*m + 1];
            verify_require(c0d > 0.0 && c1d > 0.0);
            Vec3I P0 = Pk[m];
            Vec3I P1 = Pk[m] + Iv(c0d) * Tu[m];
            Vec3I P2 = Pk[m+1] - Iv(c1d) * Tu[m+1];
            Vec3I P3 = Pk[m+1];
            // Convert Bezier to monomial:
            // P(u) = P0 + 3(P1-P0)u + 3(P0-2P1+P2)u^2 + (-P0+3P1-3P2+P3)u^3
            segs[m].c0 = P0;
            segs[m].c1 = Iv(3.0) * (P1 - P0);
            segs[m].c2 = Iv(3.0) * (P0 - Iv(2.0)*P1 + P2);
            segs[m].c3 = (P3 - P0) + Iv(3.0) * (P1 - P2);
        }

        for (int g = 0; g < 6; ++g) {
            all_segs[g].resize(K);
            for (int m = 0; m < K; ++m) {
                all_segs[g][m].c0 = Q[g].apply(segs[m].c0);
                all_segs[g][m].c1 = Q[g].apply(segs[m].c1);
                all_segs[g][m].c2 = Q[g].apply(segs[m].c2);
                all_segs[g][m].c3 = Q[g].apply(segs[m].c3);
            }
        }
    }

    // Certify exact arclength L and build certified arclength table s_tab[m*N_tab + r]
    // Uses midpoint rule with certified f'' remainder: int_{a}^{b} f(u) du in 2d*f(c) + (d^3/3)*f''(I)
    void certify_arclength(int sub_per_tab = 8) {
        s_knot.resize(K + 1);
        s_tab.resize(K * N_tab + 1);
        Iv acc_s(0.0);
        s_knot[0] = acc_s;
        s_tab[0] = acc_s;
        int total_sub = N_tab * sub_per_tab;
        verify_require(total_sub > 0 && (total_sub & (total_sub - 1)) == 0); // exact power of 2 -> exact dyadic knots!
        double inv_N_exact = 1.0 / (double)total_sub;
        double delta_exact = 0.5 * inv_N_exact;
        Iv inv3 = Iv(1.0) / Iv(3.0);

        for (int m = 0; m < K; ++m) {
            const CubicSegI& seg = segs[m];
            Vec3I jv = seg.eval_j();
            for (int r = 0; r < N_tab; ++r) {
                for (int s = 0; s < sub_per_tab; ++s) {
                    int idx = r * sub_per_tab + s;
                    double ua_d = (double)idx * inv_N_exact;
                    double ub_d = (double)(idx + 1) * inv_N_exact;
                    double uc_d = (double)(2 * idx + 1) * delta_exact;
                    Iv I(ua_d, ub_d);
                    Iv uc(uc_d);
                    Iv delta(delta_exact);
                    // Exact midpoint f(uc)
                    Vec3I vc = seg.eval_v(uc);
                    Iv v2c = norm2(vc);
                    verify_require(v2c.lo > 0.0);
                    Iv fc = isqrt(v2c);
                    // Enclose f''(I) where f = ||v||, f' = (v.a)/f, f'' = (v.j + ||a||^2 - (f')^2) / f
                    Vec3I p_e, v_e, a_e;
                    seg.eval_centered(I, p_e, v_e, a_e);
                    Iv v2_e = norm2(v_e);
                    verify_require(v2_e.lo > 0.0);
                    Iv f_e = isqrt(v2_e);
                    Iv fp_e = dot(v_e, a_e) / f_e;
                    Iv fpp_e = (dot(v_e, jv) + norm2(a_e) - sqr(fp_e)) / f_e;
                    Iv d3 = delta * sqr(delta);
                    Iv ds = (Iv(2.0) * delta) * fc + (inv3 * d3) * fpp_e;
                    verify_require(ds.lo > 0.0 && ds.valid());
                    acc_s = acc_s + ds;
                }
                s_tab[m * N_tab + r + 1] = acc_s;
            }
            s_knot[m + 1] = acc_s;
        }
        L_fund = acc_s;
        L_tot = Iv(6.0) * L_fund;
    }

    // Certified arclength interval along the chronological closed curve [0, L_tot]
    // for copy g in {0..5}, segment m in {0..K-1}, u in [u0, u1]
    Iv arclength_pos(int g, int m, double u0, double u1) const {
        int i0 = std::max(0, std::min(N_tab - 1, (int)std::floor(u0 * N_tab)));
        int i1 = std::max(0, std::min(N_tab, (int)std::ceil(u1 * N_tab)));
        // Exact s on fundamental domain [0, L_fund]
        Iv s_f(s_tab[m * N_tab + i0].lo, s_tab[m * N_tab + i1].hi);
        if (g % 2 == 0) {
            return Iv((double)g) * L_fund + s_f;
        } else {
            // Reversed orientation on odd copies: copy g starts at (g+1)*L_fund going back to g*L_fund
            return Iv((double)(g + 1)) * L_fund - s_f;
        }
    }

    // Certify curvature kappa(u) <= 1 / r_cert on all K segments!
    bool certify_curvature(double r_cert, int& total_boxes, double& max_k_upper) const {
        Iv inv_r2 = Iv(1.0) / sqr(Iv(r_cert));
        double inv_r2_lo = inv_r2.lo; // We need hi(k(I)) <= lo(1/r_cert^2)
        total_boxes = 0;
        max_k_upper = 0.0;

        for (int m = 0; m < K; ++m) {
            const CubicSegI& seg = segs[m];
            Vec3I jv = seg.eval_j();
            struct Node { double a, b; int depth; };
            std::vector<Node> stk;
            stk.push_back({0.0, 1.0, 0});

            while (!stk.empty()) {
                Node nd = stk.back(); stk.pop_back();
                total_boxes++;
                Iv I(nd.a, nd.b);
                Vec3I p_e, v_e, a_e;
                seg.eval_centered(I, p_e, v_e, a_e);
                Iv v2_e = norm2(v_e);
                if (v2_e.lo <= 0.0) return false;

                // Direct enclosure of k(I) = ||v x a||^2 / ||v||^6
                Vec3I w_e = cross(v_e, a_e);
                Iv v6_e = v2_e * sqr(v2_e);
                Iv k_dir = norm2(w_e) / v6_e;

                // Mean-value Taylor enclosure of k(I): k(uc) + k'(I) * [-rad, rad]
                Iv uc(I.mid());
                Vec3I vc = seg.eval_v(uc), ac = seg.eval_a(uc);
                Iv v2c = norm2(vc);
                Vec3I wc = cross(vc, ac);
                Iv kc = norm2(wc) / (v2c * sqr(v2c));
                // k'(u) = 2*(w . (v x j))/v^6 - 6*k*(v . a)/v^2
                Vec3I vxj_e = cross(v_e, jv);
                Iv kp_e = (Iv(2.0) * dot(w_e, vxj_e)) / v6_e - (Iv(6.0) * k_dir * dot(v_e, a_e)) / v2_e;
                double rad = I.rad();
                Iv k_mv = kc + kp_e * Iv(-rad, rad);

                double k_hi = std::min(k_dir.hi, k_mv.hi);
                if (k_hi <= inv_r2_lo) {
                    if (k_hi > max_k_upper) max_k_upper = k_hi;
                    continue;
                }
                if (nd.depth >= 28) {
                    printf("CURVATURE FAILED at seg %d [%.10f, %.10f]: k_hi=%.12f > %.12f (kc=%.12f)\n",
                           m, nd.a, nd.b, k_hi, inv_r2_lo, kc.hi);
                    return false;
                }
                double mid = 0.5 * (nd.a + nd.b);
                stk.push_back({nd.a, mid, nd.depth + 1});
                stk.push_back({mid, nd.b, nd.depth + 1});
            }
        }
        return true;
    }

    // Certify that NO doubly-critical pair (s, t) with s in copy 0 and t in copies 0..5
    // has ||gamma(s) - gamma(t)|| <= 2 * r_cert!
    bool certify_doubly_critical(double r_cert, long long& total_boxes,
                                 long long& by_arc, long long& by_dist, long long& by_dc) const {
        Iv pi_r = PI_IV * Iv(r_cert);
        double pi_r_lo = pi_r.lo; // Safe if arclength distance < pi_r_lo (strictly < pi * r_cert)
        Iv four_r2 = Iv(4.0) * sqr(Iv(r_cert));
        double four_r2_hi = four_r2.hi; // Safe if lo(||d||^2) > four_r2_hi

        std::atomic<bool> ok(true);
        std::atomic<long long> cnt_tot(0), cnt_arc(0), cnt_dist(0), cnt_dc(0);

        // Build all segment pairs (m_i in 0..K-1, g in 0..5, m_j in 0..K-1)
        struct PairJob { int mi, g, mj; };
        std::vector<PairJob> jobs;
        jobs.reserve(K * 6 * K);
        for (int mi = 0; mi < K; ++mi)
            for (int g = 0; g < 6; ++g)
                for (int mj = 0; mj < K; ++mj)
                    jobs.push_back({mi, g, mj});

        #pragma omp parallel for schedule(dynamic, 16)
        for (size_t ji = 0; ji < jobs.size(); ++ji) {
            if (!ok.load(std::memory_order_relaxed)) continue;
            int mi = jobs[ji].mi, g = jobs[ji].g, mj = jobs[ji].mj;
            const CubicSegI& si = all_segs[0][mi];
            const CubicSegI& sj = all_segs[g][mj];

            struct Box { double u0, u1, v0, v1; int depth; };
            std::vector<Box> stk;
            stk.reserve(128);
            stk.push_back({0.0, 1.0, 0.0, 1.0, 0});

            long long l_tot = 0, l_arc = 0, l_dist = 0, l_dc = 0;
            while (!stk.empty()) {
                Box b = stk.back(); stk.pop_back();
                l_tot++;

                // 1. Short-arc test: dist_gamma(I, J) < pi * r_cert
                Iv pos_i = arclength_pos(0, mi, b.u0, b.u1);
                Iv pos_j = arclength_pos(g, mj, b.v0, b.v1);
                Iv diff_s = pos_j - pos_i;
                double max_abs = std::max(std::fabs(diff_s.lo), std::fabs(diff_s.hi));
                double min_abs = diff_s.contains_zero() ? 0.0 : std::min(std::fabs(diff_s.lo), std::fabs(diff_s.hi));
                double wrap_max = r_up(L_tot.hi - min_abs);
                if (max_abs < pi_r_lo || wrap_max < pi_r_lo) {
                    l_arc++;
                    continue;
                }

                // Centered enclosures of gamma, gamma', gamma'' on I and J
                Iv I(b.u0, b.u1), J(b.v0, b.v1);
                Vec3I pi_e, vi_e, ai_e, pj_e, vj_e, aj_e;
                si.eval_centered(I, pi_e, vi_e, ai_e);
                sj.eval_centered(J, pj_e, vj_e, aj_e);

                Vec3I d_e = pj_e - pi_e;

                // 2. Distance test (direct + O(delta^2) Mean-Value Form!)
                Iv dist2_dir = norm2(d_e);
                if (dist2_dir.lo > four_r2_hi) {
                    l_dist++;
                    continue;
                }

                Iv uc(I.mid()), vc(J.mid());
                double ru = I.rad(), rv = J.rad();
                Vec3I pic = si.eval_p(uc), vic = si.eval_v(uc);
                Vec3I pjc = sj.eval_p(vc), vjc = sj.eval_v(vc);
                Vec3I dc = pjc - pic;
                Iv dist2_c = norm2(dc);

                // Mean-value form of D(u,v) = ||q(v)-p(u)||^2:
                // dD/du = -2 d.v_i, dD/dv = 2 d.v_j
                Iv d_dot_vi = dot(d_e, vi_e);
                Iv d_dot_vj = dot(d_e, vj_e);
                Iv dist2_mv = dist2_c + (Iv(-2.0) * d_dot_vi) * Iv(-ru, ru) + (Iv(2.0) * d_dot_vj) * Iv(-rv, rv);
                if (dist2_mv.lo > four_r2_hi) {
                    l_dist++;
                    continue;
                }

                // 3. Doubly-critical orthogonality tests (direct + Mean-Value Form!)
                // f1(u,v) = (q(v)-p(u)).p'(u): df1/du = -||p'||^2 + d.p'', df1/dv = q'.p'
                if (!d_dot_vi.contains_zero() || !d_dot_vj.contains_zero()) {
                    l_dc++;
                    continue;
                }
                Iv f1c = dot(dc, vic);
                Iv df1_du = dot(d_e, ai_e) - norm2(vi_e);
                Iv df1_dv = dot(vj_e, vi_e);
                Iv f1_mv = f1c + df1_du * Iv(-ru, ru) + df1_dv * Iv(-rv, rv);
                if (!f1_mv.contains_zero()) {
                    l_dc++;
                    continue;
                }
                // f2(u,v) = (q(v)-p(u)).q'(v): df2/du = -p'.q', df2/dv = ||q'||^2 + d.q''
                Iv f2c = dot(dc, vjc);
                Iv df2_du = -df1_dv;
                Iv df2_dv = norm2(vj_e) + dot(d_e, aj_e);
                Iv f2_mv = f2c + df2_du * Iv(-ru, ru) + df2_dv * Iv(-rv, rv);
                if (!f2_mv.contains_zero()) {
                    l_dc++;
                    continue;
                }

                if (b.depth >= 30) {
                    printf("DC FAILED at (mi=%d, g=%d, mj=%d) [%.8f,%.8f]x[%.8f,%.8f]: dist2_mv=[%.10f,%.10f] vs %.10f\n",
                           mi, g, mj, b.u0, b.u1, b.v0, b.v1, dist2_mv.lo, dist2_mv.hi, four_r2_hi);
                    ok.store(false, std::memory_order_relaxed);
                    break;
                }

                // Split the wider dimension (or alternate)
                double du = b.u1 - b.u0, dv = b.v1 - b.v0;
                if (du >= dv) {
                    double um = 0.5 * (b.u0 + b.u1);
                    stk.push_back({b.u0, um, b.v0, b.v1, b.depth + 1});
                    stk.push_back({um, b.u1, b.v0, b.v1, b.depth + 1});
                } else {
                    double vm = 0.5 * (b.v0 + b.v1);
                    stk.push_back({b.u0, b.u1, b.v0, vm, b.depth + 1});
                    stk.push_back({b.u0, b.u1, vm, b.v1, b.depth + 1});
                }
            }
            cnt_tot += l_tot; cnt_arc += l_arc; cnt_dist += l_dist; cnt_dc += l_dc;
        }
        total_boxes = cnt_tot; by_arc = cnt_arc; by_dist = cnt_dist; by_dc = cnt_dc;
        return ok.load();
    }

    // Rigorous topological certification via xy-projection:
    // 1. Certify x'^2 + y'^2 > 0 everywhere on [0, K] (so projection is a regular immersion).
    // 2. Certify planar curvature kappa_2d <= K2_max, so no planar self-intersection occurs
    //    within planar arclength < pi / K2_max (by the exact same cosine theorem in R^2!).
    // 3. Certify that for all pairs (s in copy 0, t in copies 0..5), outside the single
    //    isolating box B* = [u_lo, u_hi] x [v_lo, v_hi] on (mi*, g*=3, mj*) and its
    //    short planar-arclength neighborhood of diagonal, (x(s)-x(t))^2 + (y(s)-y(t))^2 > 0!
    // 4. Inside B*, certify:
    //    (a) 2x2 Jacobian det(x'(u), -x'(v); y'(u), -y'(v)) has constant nonzero sign (at most 1 crossing, transverse!),
    //    (b) Existence of a crossing in B* via exact Poincare-Miranda on rotated coordinates (F = J_c^{-1}(p(u)-q(v)))!
    //    (c) z(u) - z(v) > 0 throughout B* (strictly over-crossing)!
    // By D3 symmetry, this gives EXACTLY 3 transverse crossings around the knot with
    // alternating Gauss code O1, U2, O3, U1, O2, U3 -> uniquely the trefoil knot 3_1!
    bool certify_trefoil_topology(int cross_mi, int cross_g, int cross_mj,
                                  double u_a, double u_b, double v_a, double v_b) const {
        // Step 1: Certify planar speed > 0 and find upper bound on planar curvature kappa_2d
        double min_v2d_sq = 1e300, max_k2d_sq = 0.0;
        for (int m = 0; m < K; ++m) {
            const CubicSegI& seg = segs[m];
            for (int r = 0; r < 64; ++r) {
                Iv I((double)r / 64.0, (double)(r + 1) / 64.0);
                Vec3I pe, ve, ae;
                seg.eval_centered(I, pe, ve, ae);
                Iv v2d = sqr(ve.x) + sqr(ve.y);
                if (v2d.lo <= 0.0) { printf("TOPO FAIL: planar speed can vanish at seg %d\n", m); return false; }
                if (v2d.lo < min_v2d_sq) min_v2d_sq = v2d.lo;
                Iv cross2d = ve.x * ae.y - ve.y * ae.x;
                Iv k2d_sq = sqr(cross2d) / (v2d * sqr(v2d));
                if (k2d_sq.hi > max_k2d_sq) max_k2d_sq = k2d_sq.hi;
            }
        }
        double k2d_max = isqrt(Iv(max_k2d_sq)).hi;
        // Note: 3D arclength >= planar arclength, wait: we want planar arclength < pi/k2d_max!
        // Since planar arclength <= 3D arclength, 3D arclength < pi / k2d_max AUTOMATICALLY implies
        // planar arclength <= 3D arclength < pi / k2d_max, hence (pi(t)-pi(s)) != 0 for 0 < s_3d < pi / k2d_max!
        // (Actually even better: for planar curve with kappa_2d <= K2, chord length >= (2/K2)*sin(K2*s_2d/2) > 0
        //  for ALL 0 < s_2d < 2*pi/K2!! So 0 < s_3d < pi/K2 guarantees 0 < s_2d < pi/K2 < 2*pi/K2, hence NO self-crossing!)
        double safe_3d_arc = (PI_IV / Iv(k2d_max)).lo;
        printf("  [TOPO] min ||v_2d||^2 >= %.6f, max kappa_2d <= %.6f, safe 3D-arc diagonal strip < %.6f\n",
               min_v2d_sq, k2d_max, safe_3d_arc);

        // Step 2: Certify UNIQUE transverse over-crossing inside B* = [u_a, u_b] x [v_a, v_b]
        verify_require(cross_g == 3 && 0.0 <= u_a && u_a < u_b && u_b <= 1.0 && 0.0 <= v_a && v_a < v_b && v_b <= 1.0);
        const CubicSegI& s1 = all_segs[0][cross_mi];
        const CubicSegI& s2 = all_segs[cross_g][cross_mj];
        Iv Ib(u_a, u_b), Jb(v_a, v_b);
        Vec3I p1e, v1e, a1e, p2e, v2e, a2e;
        s1.eval_centered(Ib, p1e, v1e, a1e);
        s2.eval_centered(Jb, p2e, v2e, a2e);

        // Check z(u) - z(v) > 0 strictly on B*
        Iv dz = p1e.z - p2e.z;
        if (dz.lo <= 0.0) { printf("TOPO FAIL: dz not > 0 on B*: [%.6f, %.6f]\n", dz.lo, dz.hi); return false; }

        // Check 2x2 Jacobian determinant det(v1.x, -v2.x; v1.y, -v2.y) = -(v1.x*v2.y - v1.y*v2.x) != 0 on B*
        Iv detJ = -(v1e.x * v2e.y - v1e.y * v2e.x);
        if (detJ.contains_zero()) { printf("TOPO FAIL: detJ contains 0 on B*\n"); return false; }

        // Poincare-Miranda existence proof on preconditioned map F(u,v) = M * (p1_xy(u) - p2_xy(v))
        // where M = inv(J_mid) makes F(u,v) ~ (u - u*, v - v*)!
        Iv uc(Ib.mid()), vc(Jb.mid());
        Vec3I v1c = s1.eval_v(uc), v2c = s2.eval_v(vc);
        double j11 = v1c.x.mid(), j12 = -v2c.x.mid(), j21 = v1c.y.mid(), j22 = -v2c.y.mid();
        double detc = j11*j22 - j12*j21;
        double m11 =  j22 / detc, m12 = -j12 / detc;
        double m21 = -j21 / detc, m22 =  j11 / detc;
        Iv detM = Iv(m11)*Iv(m22) - Iv(m12)*Iv(m21);
        if (detM.contains_zero()) { printf("TOPO FAIL: preconditioner M not certified invertible\n"); return false; }
        auto eval_F = [&](const Iv& uI, const Iv& vI) -> std::pair<Iv, Iv> {
            Vec3I p1, v1, a1, p2, v2, a2;
            s1.eval_centered(uI, p1, v1, a1);
            s2.eval_centered(vI, p2, v2, a2);
            Iv fx = p1.x - p2.x, fy = p1.y - p2.y;
            return {Iv(m11)*fx + Iv(m12)*fy, Iv(m21)*fx + Iv(m22)*fy};
        };
        auto [F1_left,  _]  = eval_F(Iv(u_a), Jb);
        auto [F1_right, __] = eval_F(Iv(u_b), Jb);
        auto [___, F2_bot]  = eval_F(Ib, Iv(v_a));
        auto [____, F2_top] = eval_F(Ib, Iv(v_b));
        if (!(F1_left.hi < 0.0 && F1_right.lo > 0.0 && F2_bot.hi < 0.0 && F2_top.lo > 0.0)) {
            printf("TOPO FAIL: Poincare-Miranda failed on B*:\n  F1_L=[%.3e,%.3e] F1_R=[%.3e,%.3e] F2_B=[%.3e,%.3e] F2_T=[%.3e,%.3e]\n",
                   F1_left.lo, F1_left.hi, F1_right.lo, F1_right.hi, F2_bot.lo, F2_bot.hi, F2_top.lo, F2_top.hi);
            return false;
        }
        printf("  [TOPO] Crossing box B* = [%.5f,%.5f]x[%.5f,%.5f] on (0,%d)x(%d,%d) CERTIFIED:\n",
               u_a, u_b, v_a, v_b, cross_mi, cross_g, cross_mj);
        printf("         dz in [%.6f, %.6f] > 0, detJ in [%.6f, %.6f] != 0, Poincare-Miranda PASSED!\n",
               dz.lo, dz.hi, detJ.lo, detJ.hi);

        // Step 3: Certify NO OTHER xy-crossings for s in copy 0 and t in copies 0..5!
        // Note: copy 0 crosses copy 3 at B* (over-crossing). Does copy 0 have ANY OTHER crossing?
        // Look at the 3 crossings: (0,3), (1,4), (2,5)! So copy 0 ONLY crosses copy 3 (at B*)!
        std::atomic<bool> ok(true);
        std::atomic<long long> topo_boxes(0);
        struct PairJob { int mi, g, mj; };
        std::vector<PairJob> jobs;
        for (int mi = 0; mi < K; ++mi)
            for (int g = 0; g < 6; ++g)
                for (int mj = 0; mj < K; ++mj)
                    jobs.push_back({mi, g, mj});

        #pragma omp parallel for schedule(dynamic, 16)
        for (size_t ji = 0; ji < jobs.size(); ++ji) {
            if (!ok.load(std::memory_order_relaxed)) continue;
            int mi = jobs[ji].mi, g = jobs[ji].g, mj = jobs[ji].mj;
            const CubicSegI& si = all_segs[0][mi];
            const CubicSegI& sj = all_segs[g][mj];
            bool is_cross_pair = (mi == cross_mi && g == cross_g && mj == cross_mj);

            struct Box { double u0, u1, v0, v1; int depth; };
            std::vector<Box> stk;
            stk.push_back({0.0, 1.0, 0.0, 1.0, 0});
            long long l_cnt = 0;

            while (!stk.empty()) {
                Box b = stk.back(); stk.pop_back();
                l_cnt++;

                // Completely inside certified crossing box B*?
                if (is_cross_pair && b.u0 >= u_a && b.u1 <= u_b && b.v0 >= v_a && b.v1 <= v_b) {
                    continue;
                }

                // Short-arc diagonal exclusion (planar arclength <= 3D arclength < pi/kappa_2d)
                Iv pos_i = arclength_pos(0, mi, b.u0, b.u1);
                Iv pos_j = arclength_pos(g, mj, b.v0, b.v1);
                Iv diff_s = pos_j - pos_i;
                double max_abs = std::max(std::fabs(diff_s.lo), std::fabs(diff_s.hi));
                double min_abs = diff_s.contains_zero() ? 0.0 : std::min(std::fabs(diff_s.lo), std::fabs(diff_s.hi));
                double wrap_max = r_up(L_tot.hi - min_abs);
                if (max_abs < safe_3d_arc || wrap_max < safe_3d_arc) {
                    continue;
                }

                Iv I(b.u0, b.u1), J(b.v0, b.v1);
                Vec3I pi_e, vi_e, ai_e, pj_e, vj_e, aj_e;
                si.eval_centered(I, pi_e, vi_e, ai_e);
                sj.eval_centered(J, pj_e, vj_e, aj_e);
                Iv dxy2 = sqr(pj_e.x - pi_e.x) + sqr(pj_e.y - pi_e.y);
                if (dxy2.lo > 0.0) {
                    continue;
                }

                if (b.depth >= 28) {
                    printf("TOPO FAIL: uncertified xy-overlap at (0,%d)x(%d,%d) [%.6f,%.6f]x[%.6f,%.6f]\n",
                           mi, g, mj, b.u0, b.u1, b.v0, b.v1);
                    ok.store(false, std::memory_order_relaxed);
                    break;
                }
                double du = b.u1 - b.u0, dv = b.v1 - b.v0;
                if (du >= dv) {
                    double um = 0.5 * (b.u0 + b.u1);
                    stk.push_back({b.u0, um, b.v0, b.v1, b.depth + 1});
                    stk.push_back({um, b.u1, b.v0, b.v1, b.depth + 1});
                } else {
                    double vm = 0.5 * (b.v0 + b.v1);
                    stk.push_back({b.u0, b.u1, b.v0, vm, b.depth + 1});
                    stk.push_back({b.u0, b.u1, vm, b.v1, b.depth + 1});
                }
            }
            topo_boxes += l_cnt;
        }
        printf("  [TOPO] Global xy-crossing exclusion certified in %lld boxes (ZERO extraneous crossings)!\n",
               topo_boxes.load());
        return ok.load();
    }
};

int main(int argc, char** argv) {
    const char* path = "/Users/arceniy/workspaces/tao-constants/work/22c-trefoil/ortho_K64.txt";
    double r_cert = 0.9999998; // Target certified thickness radius
    int cross_mi = 27, cross_g = 3, cross_mj = 27;
    double u_a = 0.390, u_b = 0.398, v_a = 0.390, v_b = 0.398;

    for (int i = 1; i < argc; ++i) {
        if (!strcmp(argv[i], "--file") && i+1 < argc) path = argv[++i];
        else if (!strcmp(argv[i], "--r") && i+1 < argc) r_cert = atof(argv[++i]);
        else if (!strcmp(argv[i], "--cross") && i+7 < argc) {
            cross_mi = atoi(argv[++i]); cross_g = atoi(argv[++i]); cross_mj = atoi(argv[++i]);
            u_a = atof(argv[++i]); u_b = atof(argv[++i]); v_a = atof(argv[++i]); v_b = atof(argv[++i]);
        }
    }

    auto t0 = std::chrono::steady_clock::now();
    CertifiedCurve cc;
    cc.load(path);
    printf("=== RIGOROUS INTERVAL-ARITHMETIC TREFOIL CERTIFICATION ===\n");
    printf("Curve: %s (K=%d cubic Bezier segments per 1/6 fundamental domain, D3 symmetry)\n", path, cc.K);
    printf("Target thickness radius r_cert = %.12f\n", r_cert);

    // 1. Arclength
    cc.certify_arclength(8);
    double t1 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("[1/4] ARCLENGTH CERTIFIED in %.3fs:\n", t1);
    printf("      L in [%.12f, %.12f]  (width = %.3e)\n", cc.L_tot.lo, cc.L_tot.hi, cc.L_tot.hi - cc.L_tot.lo);

    // 2. Curvature
    int k_boxes = 0; double max_k_up = 0.0;
    bool k_ok = cc.certify_curvature(r_cert, k_boxes, max_k_up);
    double t2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("[2/4] CURVATURE (kappa <= 1/r_cert = %.12f): %s in %.3fs (%d boxes, max_k_hi=%.12f)\n",
           1.0 / r_cert, k_ok ? "PASSED" : "FAILED", t2 - t1, k_boxes, std::sqrt(max_k_up));
    if (!k_ok) return 1;

    // 3. Doubly-critical self-distance
    long long dc_tot = 0, dc_arc = 0, dc_dist = 0, dc_orth = 0;
    bool dc_ok = cc.certify_doubly_critical(r_cert, dc_tot, dc_arc, dc_dist, dc_orth);
    double t3 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("[3/4] DOUBLY-CRITICAL DISTANCE (>= 2*r_cert): %s in %.3fs\n",
           dc_ok ? "PASSED" : "FAILED", t3 - t2);
    printf("      total_boxes=%lld (arc=%lld, dist=%lld, non_dc=%lld)\n", dc_tot, dc_arc, dc_dist, dc_orth);
    if (!dc_ok) return 1;

    // 4. Topology
    bool topo_ok = cc.certify_trefoil_topology(cross_mi, cross_g, cross_mj, u_a, u_b, v_a, v_b);
    double t4 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("[4/4] TREFOIL TOPOLOGY (3-crossing alternating diagram): %s in %.3fs\n",
           topo_ok ? "PASSED" : "FAILED", t4 - t3);
    if (!topo_ok) return 1;

    Iv rop_upper = cc.L_tot / Iv(r_cert);
    printf("\n==========================================================\n");
    printf("ALL 4 RIGOROUS CERTIFICATES PASSED in %.3fs total!\n", t4);
    printf("CERTIFIED UPPER BOUND:  C_22c <= L(3_1) <= %.10f\n", rop_upper.hi);
    printf("==========================================================\n");
    return 0;
}
