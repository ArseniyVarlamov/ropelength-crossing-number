#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
// Unconditional runtime check (never stripped by -DNDEBUG)
#define verify_require(cond) do { if (!(cond)) { std::fprintf(stderr, "VERIFICATION CHECK FAILED at %s:%d: %s\n", __FILE__, __LINE__, #cond); std::exit(2); } } while (0)
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>
#include <atomic>
#ifdef _OPENMP
#include <omp.h>
#endif

// ============================================================================
// 100% ZERO-FLOAT, COMPILER-PROOF, EXACT-INTEGER FIXED-POINT INTERVAL ENGINE
//
// ZERO floating-point types (no float, no double, no <cmath>, no fesetround)
// are used anywhere in the mathematical verification!
//
// Every real interval [lo / 2^52, hi / 2^52] is represented by exact int64_t
// endpoints with hard overflow guard |val| <= 2^62 (real range [-1024, +1024]).
// Every +, -, *, /, sqrt uses exact 128-bit integer arithmetic (__int128 /
// unsigned __int128) with mathematically exact floor/ceil directed rounding,
// and every integer sqrt explicitly asserts r^2 <= X < (r+1)^2 at runtime.
// ============================================================================

using i64  = int64_t;
using u64  = uint64_t;
using i128 = __int128;
using u128 = unsigned __int128;

static constexpr int SCALE_BITS = 52;
static constexpr i64 ONE = (1LL << SCALE_BITS);
static constexpr i64 LIM = (1LL << 62); // exact real range [-1024, +1024]

static inline i64 check_i64(i128 x) {
    verify_require(x >= -(i128)LIM && x <= (i128)LIM);
    return (i64)x;
}

static inline i64 floor_shr52(i128 x) {
    constexpr u128 MASK = ((u128)1 << SCALE_BITS) - 1;
    i128 q;
    if (x >= 0) {
        q = (i128)(((u128)x) >> SCALE_BITS);
    } else {
        u128 ax = (u128)(-x);
        q = -(i128)((ax + MASK) >> SCALE_BITS);
    }
    return check_i64(q);
}

static inline i64 ceil_shr52(i128 x) {
    constexpr u128 MASK = ((u128)1 << SCALE_BITS) - 1;
    i128 q;
    if (x >= 0) {
        q = (i128)((((u128)x) + MASK) >> SCALE_BITS);
    } else {
        u128 ax = (u128)(-x);
        q = -(i128)(ax >> SCALE_BITS);
    }
    return check_i64(q);
}

static inline i64 div_floor(i64 a, i64 b) {
    verify_require(b != 0);
    i128 num = ((i128)a) << SCALE_BITS;
    i128 den = (i128)b;
    if (den < 0) { num = -num; den = -den; }
    i128 q = num / den;
    i128 r = num % den;
    if (r < 0) q -= 1;
    return check_i64(q);
}

static inline i64 div_ceil(i64 a, i64 b) {
    verify_require(b != 0);
    i128 num = ((i128)a) << SCALE_BITS;
    i128 den = (i128)b;
    if (den < 0) { num = -num; den = -den; }
    i128 q = num / den;
    i128 r = num % den;
    if (r > 0) q += 1;
    return check_i64(q);
}

// Self-certifying exact integer floor square root of u128 X (< 2^116)
static inline u64 u128_isqrt_floor(u128 X) {
    if (X == 0) return 0;
    // Initial overestimate via bit length
    int bits = 0;
    u128 t = X;
    if (t >> 64) { bits += 64; t >>= 64; }
    u64 t64 = (u64)t;
    while (t64) { bits++; t64 >>= 1; }
    u128 r = (u128)1 << ((bits + 1) / 2);
    while (true) {
        u128 nr = (r + X / r) >> 1;
        if (nr >= r) break;
        r = nr;
    }
    // Explicitly certify r^2 <= X < (r+1)^2 at runtime!
    while ((r + 1) * (r + 1) <= X) r++;
    while (r * r > X) r--;
    verify_require(r * r <= X && (r + 1) * (r + 1) > X);
    return (u64)r;
}

static inline i64 sqrt_floor(i64 a) {
    verify_require(a >= 0);
    u128 X = ((u128)(u64)a) << SCALE_BITS;
    u64 r = u128_isqrt_floor(X);
    return check_i64((i128)r);
}

static inline i64 sqrt_ceil(i64 a) {
    verify_require(a >= 0);
    u128 X = ((u128)(u64)a) << SCALE_BITS;
    u64 r = u128_isqrt_floor(X);
    if ((u128)r * (u128)r < X) r++;
    verify_require((u128)r * (u128)r >= X);
    return check_i64((i128)r);
}

struct IntIv {
    i64 lo, hi;
    IntIv() : lo(0), hi(0) {}
    IntIv(i64 l, i64 h) : lo(l), hi(h) { verify_require(l <= h); }

    static IntIv exact_raw(i64 v) { return IntIv(v, v); }
    static IntIv from_int(i64 n)  { return IntIv(check_i64((i128)n * ONE), check_i64((i128)n * ONE)); }
    static IntIv from_dyadic(i64 num, int shift_down) {
        // Exact num / 2^shift_down when shift_down <= SCALE_BITS
        verify_require(shift_down >= 0 && shift_down <= SCALE_BITS);
        i64 v = check_i64((i128)num << (SCALE_BITS - shift_down));
        return IntIv(v, v);
    }

    i64 mid() const {
        i128 s = (i128)lo + (i128)hi;
        if (s >= 0) return (i64)(s >> 1);
        return -(i64)(((-s) + 1) >> 1);
    }
    i64 rad() const {
        i64 m = mid();
        i128 r1 = (i128)hi - (i128)m;
        i128 r2 = (i128)m - (i128)lo;
        return check_i64(r1 >= r2 ? r1 : r2);
    }
    bool contains_zero() const { return lo <= 0 && hi >= 0; }
};

static inline IntIv operator+(const IntIv& a, const IntIv& b) {
    return IntIv(check_i64((i128)a.lo + b.lo), check_i64((i128)a.hi + b.hi));
}
static inline IntIv operator-(const IntIv& a, const IntIv& b) {
    return IntIv(check_i64((i128)a.lo - b.hi), check_i64((i128)a.hi - b.lo));
}
static inline IntIv operator-(const IntIv& a) {
    return IntIv(check_i64(-(i128)a.hi), check_i64(-(i128)a.lo));
}
static inline IntIv scale_int(const IntIv& a, i64 k) {
    if (k >= 0) return IntIv(check_i64((i128)a.lo * k), check_i64((i128)a.hi * k));
    return IntIv(check_i64((i128)a.hi * k), check_i64((i128)a.lo * k));
}
static inline IntIv shl_exact(const IntIv& a, int sh) {
    verify_require(sh >= 0 && sh <= 30);
    return IntIv(check_i64((i128)a.lo << sh), check_i64((i128)a.hi << sh));
}
static inline IntIv operator*(const IntIv& a, const IntIv& b) {
    i128 p1 = (i128)a.lo * b.lo;
    i128 p2 = (i128)a.lo * b.hi;
    i128 p3 = (i128)a.hi * b.lo;
    i128 p4 = (i128)a.hi * b.hi;
    i128 mn = std::min(std::min(p1, p2), std::min(p3, p4));
    i128 mx = std::max(std::max(p1, p2), std::max(p3, p4));
    return IntIv(floor_shr52(mn), ceil_shr52(mx));
}
static inline IntIv sqr(const IntIv& a) {
    if (a.lo <= 0 && a.hi >= 0) {
        i128 p1 = (i128)a.lo * a.lo;
        i128 p2 = (i128)a.hi * a.hi;
        return IntIv(0, ceil_shr52(p1 >= p2 ? p1 : p2));
    }
    i128 p1 = (i128)a.lo * a.lo;
    i128 p2 = (i128)a.hi * a.hi;
    i64 l = floor_shr52(p1 <= p2 ? p1 : p2);
    return IntIv(l < 0 ? 0 : l, ceil_shr52(p1 >= p2 ? p1 : p2));
}
static inline IntIv operator/(const IntIv& a, const IntIv& b) {
    verify_require(b.lo > 0 || b.hi < 0);
    i64 l1 = div_floor(a.lo, b.lo), l2 = div_floor(a.lo, b.hi);
    i64 l3 = div_floor(a.hi, b.lo), l4 = div_floor(a.hi, b.hi);
    i64 h1 = div_ceil(a.lo, b.lo),  h2 = div_ceil(a.lo, b.hi);
    i64 h3 = div_ceil(a.hi, b.lo),  h4 = div_ceil(a.hi, b.hi);
    return IntIv(std::min(std::min(l1, l2), std::min(l3, l4)),
                 std::max(std::max(h1, h2), std::max(h3, h4)));
}
static inline IntIv isqrt(const IntIv& a) {
    verify_require(a.lo >= 0);
    return IntIv(sqrt_floor(a.lo), sqrt_ceil(a.hi));
}

// Pure integer exact decimal string parser -> IntIv enclosing exact decimal value!
static IntIv parse_decimal_iv(const char* s) {
    while (*s == ' ' || *s == '\t' || *s == '\n' || *s == '\r') s++;
    bool neg = false;
    if (*s == '-') { neg = true; s++; }
    else if (*s == '+') { s++; }

    u128 lo = 0, hi = 0;
    int exp10 = 0;
    bool seen_dot = false;
    int sig_digits = 0;
    bool truncated = false;
    while ((*s >= '0' && *s <= '9') || *s == '.') {
        if (*s == '.') { verify_require(!seen_dot); seen_dot = true; s++; continue; }
        int d = *s - '0';
        s++;
        if (sig_digits == 0 && d == 0) {
            if (seen_dot) exp10--;
            continue;
        }
        if (sig_digits < 24) {
            lo = lo * 10 + (u128)d;
            hi = hi * 10 + (u128)d;
            sig_digits++;
            if (seen_dot) exp10--;
        } else {
            if (d != 0) truncated = true;
            if (!seen_dot) exp10++;
        }
    }
    if (truncated) hi += 1;
    if (*s == 'e' || *s == 'E') {
        s++;
        int esign = 1;
        if (*s == '-') { esign = -1; s++; }
        else if (*s == '+') { s++; }
        int eval = 0;
        while (*s >= '0' && *s <= '9') { eval = eval * 10 + (*s - '0'); s++; }
        exp10 += esign * eval;
    }
    if (lo == 0 && hi == 0) return IntIv(0, 0);

    int p2 = SCALE_BITS;
    int p10 = exp10;
    constexpr u128 LIM_10 = ((u128)1 << 120);
    constexpr u128 LIM_2  = ((u128)1 << 126);
    while (p2 > 0 || p10 != 0) {
        if (p10 > 0 && hi < LIM_10) {
            lo *= 10; hi *= 10; p10--;
        } else if (p2 > 0 && hi < LIM_2) {
            lo <<= 1; hi <<= 1; p2--;
        } else if (p10 < 0) {
            lo = lo / 10;
            hi = (hi + 9) / 10;
            p10++;
        } else {
            verify_require(false && "decimal literal overflow");
        }
    }
    i64 l64 = check_i64((i128)lo);
    i64 h64 = check_i64((i128)hi);
    return neg ? IntIv(-h64, -l64) : IntIv(l64, h64);
}

// Pure integer exact decimal formatting: round_up=true rounds strictly UP, false strictly DOWN
static std::string format_fixed(i64 raw, int dec_digits, bool round_up) {
    bool neg = (raw < 0);
    u128 ax = neg ? (u128)(-(i128)raw) : (u128)raw;
    u128 pow10 = 1;
    for (int i = 0; i < dec_digits; ++i) pow10 *= 10;
    u128 scaled = ax * pow10;
    constexpr u128 MASK = ((u128)1 << SCALE_BITS) - 1;
    bool up_mag = neg ? !round_up : round_up;
    u128 q = up_mag ? ((scaled + MASK) >> SCALE_BITS) : (scaled >> SCALE_BITS);
    u128 ip = q / pow10;
    u128 fp = q % pow10;
    char buf[128];
    char fbuf[32];
    for (int i = dec_digits - 1; i >= 0; --i) { fbuf[i] = '0' + (int)(fp % 10); fp /= 10; }
    fbuf[dec_digits] = '\0';
    snprintf(buf, sizeof(buf), "%s%llu.%s", (neg && (ip > 0 || q > 0)) ? "-" : "", (unsigned long long)ip, fbuf);
    return std::string(buf);
}

struct Vec3I { IntIv x, y, z; };
static inline Vec3I operator-(const Vec3I& a) { return {-a.x, -a.y, -a.z}; }
static inline Vec3I operator+(const Vec3I& a, const Vec3I& b) { return {a.x+b.x, a.y+b.y, a.z+b.z}; }
static inline Vec3I operator-(const Vec3I& a, const Vec3I& b) { return {a.x-b.x, a.y-b.y, a.z-b.z}; }
static inline Vec3I operator*(const IntIv& s, const Vec3I& a) { return {s*a.x, s*a.y, s*a.z}; }
static inline Vec3I scale_vec(const Vec3I& a, i64 k) { return {scale_int(a.x, k), scale_int(a.y, k), scale_int(a.z, k)}; }
static inline IntIv dot(const Vec3I& a, const Vec3I& b) { return a.x*b.x + a.y*b.y + a.z*b.z; }
static inline IntIv norm2(const Vec3I& a) { return sqr(a.x) + sqr(a.y) + sqr(a.z); }
static inline Vec3I cross(const Vec3I& a, const Vec3I& b) {
    return {a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x};
}

struct Mat3I {
    IntIv m[3][3];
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
            IntIv s = IntIv::from_int(0);
            for (int k = 0; k < 3; ++k) s = s + A.m[i][k] * B.m[k][j];
            C.m[i][j] = s;
        }
    return C;
}

// General degree-d (d=3 or d=5) polynomial segment with exact power-of-2 time scaling:
//   t = u / 2^e in [0, 2^-e],   P(t) = sum_{k=0}^deg c[k] * t^k
// Scaling by 2^e keeps ||dP/dt|| ~ 1 so fixed-point 2^-52 loses ZERO precision in ||v||^6!
struct PolySegI {
    int deg;          // 3 or 5
    int e_shift;      // t_max = ONE >> e_shift
    Vec3I c[6];       // monomial coeffs wrt t in [0, 2^-e_shift]

    i64 t_max_raw() const { return ONE >> e_shift; }

    Vec3I eval_p(const IntIv& t) const {
        Vec3I r = c[deg];
        for (int k = deg - 1; k >= 0; --k) r = c[k] + t * r;
        return r;
    }
    Vec3I eval_v(const IntIv& t) const {
        Vec3I r = scale_vec(c[deg], deg);
        for (int k = deg - 1; k >= 1; --k) r = scale_vec(c[k], k) + t * r;
        return r;
    }
    Vec3I eval_a(const IntIv& t) const {
        Vec3I r = scale_vec(c[deg], deg * (deg - 1));
        for (int k = deg - 1; k >= 2; --k) r = scale_vec(c[k], k * (k - 1)) + t * r;
        return r;
    }
    Vec3I eval_j(const IntIv& t) const {
        if (deg == 3) return scale_vec(c[3], 6);
        Vec3I r = scale_vec(c[5], 60);
        r = scale_vec(c[4], 24) + t * r;
        r = scale_vec(c[3], 6)  + t * r;
        return r;
    }

    // Exact division-free Taylor-shift centered enclosure on interval I = [t0, t1]:
    // P(tc + h) = sum_{k=0}^deg b[k] h^k, where b[k] = sum_{j=k}^deg C(j,k) c[j] tc^(j-k)
    void eval_centered(const IntIv& I, Vec3I& p_enc, Vec3I& v_enc, Vec3I& a_enc, Vec3I* j_enc = nullptr) const {
        IntIv tc = IntIv::exact_raw(I.mid());
        i64 r = I.rad();
        IntIv h(-r, r);
        IntIv h2 = sqr(h);
        IntIv h3 = h * h2;
        if (deg == 3) {
            Vec3I b3 = c[3];
            Vec3I b2 = c[2] + scale_vec(tc * c[3], 3);
            Vec3I b1 = c[1] + tc * (scale_vec(c[2], 2) + scale_vec(tc * c[3], 3));
            Vec3I b0 = c[0] + tc * (c[1] + tc * (c[2] + tc * c[3]));
            p_enc = b0 + h * b1 + h2 * b2 + h3 * b3;
            v_enc = b1 + scale_vec(h * b2, 2) + scale_vec(h2 * b3, 3);
            a_enc = scale_vec(b2, 2) + scale_vec(h * b3, 6);
            if (j_enc) *j_enc = scale_vec(b3, 6);
        } else {
            IntIv h4 = sqr(h2);
            IntIv h5 = h * h4;
            IntIv tc2 = sqr(tc);
            IntIv tc3 = tc * tc2;
            IntIv tc4 = sqr(tc2);
            Vec3I b5 = c[5];
            Vec3I b4 = c[4] + scale_vec(tc * c[5], 5);
            Vec3I b3 = c[3] + scale_vec(tc * c[4], 4) + scale_vec(tc2 * c[5], 10);
            Vec3I b2 = c[2] + scale_vec(tc * c[3], 3) + scale_vec(tc2 * c[4], 6) + scale_vec(tc3 * c[5], 10);
            Vec3I b1 = c[1] + scale_vec(tc * c[2], 2) + scale_vec(tc2 * c[3], 3) + scale_vec(tc3 * c[4], 4) + scale_vec(tc4 * c[5], 5);
            Vec3I b0 = eval_p(tc);
            p_enc = b0 + h * b1 + h2 * b2 + h3 * b3 + h4 * b4 + h5 * b5;
            v_enc = b1 + scale_vec(h * b2, 2) + scale_vec(h2 * b3, 3) + scale_vec(h3 * b4, 4) + scale_vec(h4 * b5, 5);
            a_enc = scale_vec(b2, 2) + scale_vec(h * b3, 6) + scale_vec(h2 * b4, 12) + scale_vec(h3 * b5, 20);
            if (j_enc) *j_enc = scale_vec(b3, 6) + scale_vec(h * b4, 24) + scale_vec(h2 * b5, 60);
        }
    }
};

struct CertifiedCurveInt {
    int deg = 3;
    int K = 0;
    IntIv S3;       // sqrt(3)/2
    IntIv PI_IV;    // exact enclosure of pi: [14148475504056880, 14148475504056881] / 2^52
    Mat3I Q[6];
    std::vector<PolySegI> segs;
    std::vector<PolySegI> all_segs[6];
    std::vector<IntIv> s_knot;
    IntIv L_fund, L_tot;
    static constexpr int N_tab = 64; // exact power of 2
    std::vector<IntIv> s_tab;

    void load(const char* path) {
        // Exact certified sqrt(3)/2 in pure integer arithmetic
        S3 = isqrt(IntIv::from_int(3)) / IntIv::from_int(2);
        IntIv chk3 = scale_int(sqr(S3), 4);
        verify_require(chk3.lo <= 3 * ONE && chk3.hi >= 3 * ONE);

        // Exact integer enclosure of pi * 2^52 = 14148475504056880.5515...
        PI_IV = IntIv(14148475504056880LL, 14148475504056881LL);

        IntIv Z0 = IntIv::from_int(0);
        IntIv P1 = IntIv::from_int(1);
        IntIv M1 = IntIv::from_int(-1);
        IntIv MH = IntIv::from_dyadic(-1, 1); // exact -0.5

        Mat3I I_m, R_m, F_m;
        for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) {
            I_m.m[i][j] = (i == j) ? P1 : Z0;
            R_m.m[i][j] = Z0;
            F_m.m[i][j] = Z0;
        }
        R_m.m[0][0] = MH;  R_m.m[0][1] = S3; R_m.m[0][2] = Z0;
        R_m.m[1][0] = -S3; R_m.m[1][1] = MH; R_m.m[1][2] = Z0;
        R_m.m[2][2] = P1;
        F_m.m[0][0] = P1;  F_m.m[1][1] = M1; F_m.m[2][2] = M1;
        Mat3I R2_m = matmul(R_m, R_m);

        Q[0] = I_m;
        Q[1] = matmul(R_m, F_m);
        Q[2] = R_m;
        Q[3] = matmul(R2_m, F_m);
        Q[4] = R2_m;
        Q[5] = F_m;

        // Read tokens as exact strings -> pure integer decimal parsing (ZERO strtod!)
        FILE* fp = fopen(path, "r");
        verify_require(fp != nullptr);
        char line[256];
        verify_require(fgets(line, sizeof(line), fp) != nullptr);
        int a1 = 0, a2 = 0;
        int n_hdr = sscanf(line, "%d %d", &a1, &a2);
        if (n_hdr == 2) { deg = a1; K = a2; }
        else { verify_require(n_hdr == 1); deg = 3; K = a1; }
        verify_require((deg == 3 || deg == 5) && K >= 1);

        int n_vals = (deg == 3) ? (8 * K) : (14 * K);
        std::vector<IntIv> x(n_vals);
        char tok[128];
        for (int i = 0; i < n_vals; ++i) {
            verify_require(fscanf(fp, "%127s", tok) == 1);
            x[i] = parse_decimal_iv(tok);
        }
        fclose(fp);

        Vec3I e_r   = {MH, S3, Z0};
        Vec3I e_phi = {-S3, MH, Z0};
        Vec3I e_z   = {Z0, Z0, P1};

        std::vector<Vec3I> Pk(K + 1), Tk(K + 1), Tu(K + 1);
        Pk[0] = {x[0], Z0, Z0};
        Tk[0] = {Z0, x[1], x[2]};
        for (int m = 1; m < K; ++m) {
            int off = 3 + 6 * (m - 1);
            Pk[m] = {x[off], x[off+1], x[off+2]};
            Tk[m] = {x[off+3], x[off+4], x[off+5]};
        }
        int offK = 6 * K - 3;
        Pk[K] = x[offK] * e_r;
        Tk[K] = x[offK+1] * e_phi + x[offK+2] * e_z;

        for (int m = 0; m <= K; ++m) {
            IntIv n2 = norm2(Tk[m]);
            verify_require(n2.lo > 0);
            Tu[m] = (P1 / isqrt(n2)) * Tk[m];
        }

        int offS = 6 * K;
        segs.resize(K);
        for (int m = 0; m < K; ++m) {
            Vec3I mono[6];
            for (int k = 0; k < 6; ++k) mono[k] = {Z0, Z0, Z0};
            if (deg == 3) {
                IntIv c0i = x[offS + 2*m], c1i = x[offS + 2*m + 1];
                verify_require(c0i.lo > 0 && c1i.lo > 0);
                Vec3I P0 = Pk[m];
                Vec3I P1b = Pk[m] + c0i * Tu[m];
                Vec3I P2b = Pk[m+1] - c1i * Tu[m+1];
                Vec3I P3 = Pk[m+1];
                mono[0] = P0;
                mono[1] = scale_vec(P1b - P0, 3);
                mono[2] = scale_vec(P0 - scale_vec(P1b, 2) + P2b, 3);
                mono[3] = (P3 - P0) + scale_vec(P1b - P2b, 3);
            } else {
                int base = offS + 8 * m;
                IntIv c0i = x[base], c1i = x[base + 1];
                verify_require(c0i.lo > 0 && c1i.lo > 0);
                Vec3I P0 = Pk[m];
                Vec3I P1b = Pk[m] + c0i * Tu[m];
                Vec3I P2b = {x[base+2], x[base+3], x[base+4]};
                Vec3I P3b = {x[base+5], x[base+6], x[base+7]};
                Vec3I P4b = Pk[m+1] - c1i * Tu[m+1];
                Vec3I P5 = Pk[m+1];
                mono[0] = P0;
                mono[1] = scale_vec(P1b - P0, 5);
                mono[2] = scale_vec(P0 - scale_vec(P1b, 2) + P2b, 10);
                mono[3] = scale_vec(-P0 + scale_vec(P1b, 3) - scale_vec(P2b, 3) + P3b, 10);
                mono[4] = scale_vec(P0 - scale_vec(P1b, 4) + scale_vec(P2b, 6) - scale_vec(P3b, 4) + P4b, 5);
                mono[5] = -P0 + scale_vec(P1b, 5) - scale_vec(P2b, 10) + scale_vec(P3b, 10) - scale_vec(P4b, 5) + P5;
            }
            // Pick exact power-of-2 time scaling e_shift so ||c1 * 2^e|| ~ 1 and all k! |c_k| 2^(k*e) stay tiny
            int max_e = (deg == 3) ? 6 : 3;
            int e_pick = 0;
            i64 v_est = isqrt(norm2(mono[1])).hi; // approx ||v(0)||
            while (e_pick < max_e && (v_est << e_pick) < (ONE / 2)) e_pick++;
            // Also verify no coefficient grows > 64 after scaling
            auto max_abs_vec = [](const Vec3I& v) -> u64 {
                auto ma = [](const IntIv& iv) -> u64 {
                    i64 a = iv.lo < 0 ? -iv.lo : iv.lo;
                    i64 b = iv.hi < 0 ? -iv.hi : iv.hi;
                    return (u64)(a > b ? a : b);
                };
                return std::max(ma(v.x), std::max(ma(v.y), ma(v.z)));
            };
            while (e_pick > 0) {
                bool ok_e = true;
                for (int k = 1; k <= deg; ++k) {
                    u128 sc = (u128)max_abs_vec(mono[k]) << (k * e_pick);
                    if (sc > ((u128)64 * ONE)) { ok_e = false; break; }
                }
                if (ok_e) break;
                e_pick--;
            }

            segs[m].deg = deg;
            segs[m].e_shift = e_pick;
            for (int k = 0; k <= deg; ++k) {
                segs[m].c[k] = {
                    shl_exact(mono[k].x, k * e_pick),
                    shl_exact(mono[k].y, k * e_pick),
                    shl_exact(mono[k].z, k * e_pick)
                };
            }
            for (int k = deg + 1; k < 6; ++k) segs[m].c[k] = {Z0, Z0, Z0};
        }

        for (int g = 0; g < 6; ++g) {
            all_segs[g].resize(K);
            for (int m = 0; m < K; ++m) {
                all_segs[g][m].deg = deg;
                all_segs[g][m].e_shift = segs[m].e_shift;
                for (int k = 0; k <= deg; ++k) all_segs[g][m].c[k] = Q[g].apply(segs[m].c[k]);
                for (int k = deg + 1; k < 6; ++k) all_segs[g][m].c[k] = {Z0, Z0, Z0};
            }
        }
    }

    // [1/4] Certified arclength via exact dyadic midpoint rule + certified f'' remainder
    void certify_arclength(int sub_per_tab = 8) {
        int total_sub = N_tab * sub_per_tab;
        verify_require((total_sub & (total_sub - 1)) == 0);
        int sub_bits = 0;
        for (int t = total_sub; t > 1; t >>= 1) sub_bits++;

        s_knot.resize(K + 1);
        s_tab.resize(K * N_tab + 1);
        IntIv acc_s = IntIv::from_int(0);
        s_knot[0] = acc_s;
        s_tab[0] = acc_s;
        IntIv inv3 = IntIv::from_int(1) / IntIv::from_int(3);

        for (int m = 0; m < K; ++m) {
            const PolySegI& seg = segs[m];
            int step_shift = seg.e_shift + sub_bits;
            verify_require(step_shift + 1 <= SCALE_BITS);
            i64 step_raw = ONE >> step_shift;
            i64 half_raw = ONE >> (step_shift + 1);
            IntIv delta = IntIv::exact_raw(half_raw);
            IntIv two_delta = IntIv::exact_raw(step_raw);
            IntIv d3_div3 = inv3 * (delta * sqr(delta));

            for (int r = 0; r < N_tab; ++r) {
                for (int s = 0; s < sub_per_tab; ++s) {
                    int idx = r * sub_per_tab + s;
                    i64 ta = (i64)idx * step_raw;
                    i64 tb = (i64)(idx + 1) * step_raw;
                    i64 tc = ta + half_raw;
                    IntIv I(ta, tb);
                    Vec3I vc = seg.eval_v(IntIv::exact_raw(tc));
                    IntIv v2c = norm2(vc);
                    verify_require(v2c.lo > 0);
                    IntIv fc = isqrt(v2c);

                    Vec3I p_e, v_e, a_e, j_e;
                    seg.eval_centered(I, p_e, v_e, a_e, &j_e);
                    IntIv v2_e = norm2(v_e);
                    verify_require(v2_e.lo > 0);
                    IntIv f_e = isqrt(v2_e);
                    IntIv fp_e = dot(v_e, a_e) / f_e;
                    IntIv fpp_e = (dot(v_e, j_e) + norm2(a_e) - sqr(fp_e)) / f_e;
                    IntIv ds = two_delta * fc + d3_div3 * fpp_e;
                    verify_require(ds.lo > 0);
                    acc_s = acc_s + ds;
                }
                s_tab[m * N_tab + r + 1] = acc_s;
            }
            s_knot[m + 1] = acc_s;
        }
        L_fund = acc_s;
        L_tot = scale_int(L_fund, 6);
    }

    // Exact integer arclength position for t in [t0, t1] (where t in [0, ONE >> e_shift])
    IntIv arclength_pos(int g, int m, i64 t0, i64 t1) const {
        int e = segs[m].e_shift;
        // Convert t in [0, ONE >> e] to u_tab = (t << e) * N_tab / ONE = t >> (52 - e - 6)
        int sh = SCALE_BITS - e - 6; // since N_tab = 64 = 2^6
        i64 mask = (1LL << sh) - 1;
        int i0 = (int)(t0 >> sh);
        int i1 = (int)((t1 + mask) >> sh);
        if (i0 < 0) i0 = 0; if (i0 >= N_tab) i0 = N_tab - 1;
        if (i1 < 0) i1 = 0; if (i1 > N_tab) i1 = N_tab;
        IntIv s_f(s_tab[m * N_tab + i0].lo, s_tab[m * N_tab + i1].hi);
        if (g % 2 == 0) return scale_int(L_fund, g) + s_f;
        return scale_int(L_fund, g + 1) - s_f;
    }

    // [2/4] Certify curvature kappa^2 <= 1 / r_cert^2 everywhere
    bool certify_curvature(const IntIv& r_cert, int& total_boxes, i64& max_k2_hi) const {
        IntIv inv_r2 = IntIv::from_int(1) / sqr(r_cert);
        i64 inv_r2_lo = inv_r2.lo;
        total_boxes = 0;
        max_k2_hi = 0;

        for (int m = 0; m < K; ++m) {
            const PolySegI& seg = segs[m];
            struct Node { i64 a, b; int depth; };
            std::vector<Node> stk;
            stk.push_back({0, seg.t_max_raw(), 0});

            while (!stk.empty()) {
                Node nd = stk.back(); stk.pop_back();
                total_boxes++;
                IntIv I(nd.a, nd.b);
                Vec3I p_e, v_e, a_e, j_e;
                seg.eval_centered(I, p_e, v_e, a_e, &j_e);
                IntIv v2_e = norm2(v_e);
                if (v2_e.lo <= 0) return false;

                Vec3I w_e = cross(v_e, a_e);
                IntIv v6_e = v2_e * sqr(v2_e);
                IntIv k_dir = norm2(w_e) / v6_e;

                // Mean-value form k(tc) + k'(I) * [-rad, rad]
                IntIv tc = IntIv::exact_raw(I.mid());
                Vec3I vc = seg.eval_v(tc), ac = seg.eval_a(tc);
                IntIv v2c = norm2(vc);
                Vec3I wc = cross(vc, ac);
                IntIv kc = norm2(wc) / (v2c * sqr(v2c));
                Vec3I vxj_e = cross(v_e, j_e);
                IntIv kp_e = scale_int(dot(w_e, vxj_e), 2) / v6_e
                           - scale_int(k_dir * dot(v_e, a_e), 6) / v2_e;
                i64 rad = I.rad();
                IntIv k_mv = kc + kp_e * IntIv(-rad, rad);

                i64 k_hi = std::min(k_dir.hi, k_mv.hi);
                if (k_hi <= inv_r2_lo) {
                    if (k_hi > max_k2_hi) max_k2_hi = k_hi;
                    continue;
                }
                if (nd.depth >= 26) {
                    printf("INT128 CURVATURE FAILED at seg %d\n", m);
                    return false;
                }
                i64 mid = (nd.a + nd.b) >> 1;
                stk.push_back({nd.a, mid, nd.depth + 1});
                stk.push_back({mid, nd.b, nd.depth + 1});
            }
        }
        return true;
    }

    // [3/4] Certify NO doubly-critical pair with ||d|| <= 2*r_cert
    bool certify_doubly_critical(const IntIv& r_cert, long long& total_boxes,
                                 long long& by_arc, long long& by_dist, long long& by_dc) const {
        i64 pi_r_lo = (PI_IV * r_cert).lo;
        i64 four_r2_hi = scale_int(sqr(r_cert), 4).hi;

        std::atomic<bool> ok(true);
        std::atomic<long long> cnt_tot(0), cnt_arc(0), cnt_dist(0), cnt_dc(0);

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
            const PolySegI& si = all_segs[0][mi];
            const PolySegI& sj = all_segs[g][mj];

            struct Box { i64 u0, u1, v0, v1; int depth; };
            std::vector<Box> stk;
            stk.reserve(128);
            stk.push_back({0, si.t_max_raw(), 0, sj.t_max_raw(), 0});

            long long l_tot = 0, l_arc = 0, l_dist = 0, l_dc = 0;
            while (!stk.empty()) {
                Box b = stk.back(); stk.pop_back();
                l_tot++;

                // 1. Short-arc test: dist_gamma(I, J) < pi * r_cert
                IntIv pos_i = arclength_pos(0, mi, b.u0, b.u1);
                IntIv pos_j = arclength_pos(g, mj, b.v0, b.v1);
                IntIv diff_s = pos_j - pos_i;
                i64 alo = diff_s.lo < 0 ? -diff_s.lo : diff_s.lo;
                i64 ahi = diff_s.hi < 0 ? -diff_s.hi : diff_s.hi;
                i64 max_abs = alo > ahi ? alo : ahi;
                i64 min_abs = diff_s.contains_zero() ? 0 : (alo < ahi ? alo : ahi);
                i64 wrap_max = check_i64((i128)L_tot.hi - min_abs);
                if (max_abs < pi_r_lo || wrap_max < pi_r_lo) {
                    l_arc++; continue;
                }

                IntIv I(b.u0, b.u1), J(b.v0, b.v1);
                Vec3I pi_e, vi_e, ai_e, pj_e, vj_e, aj_e;
                si.eval_centered(I, pi_e, vi_e, ai_e);
                sj.eval_centered(J, pj_e, vj_e, aj_e);
                Vec3I d_e = pj_e - pi_e;

                // 2. Direct + O(delta^2) mean-value distance test
                if (norm2(d_e).lo > four_r2_hi) { l_dist++; continue; }

                IntIv uc = IntIv::exact_raw(I.mid()), vc = IntIv::exact_raw(J.mid());
                i64 ru = I.rad(), rv = J.rad();
                Vec3I pic = si.eval_p(uc), vic = si.eval_v(uc);
                Vec3I pjc = sj.eval_p(vc), vjc = sj.eval_v(vc);
                Vec3I dc = pjc - pic;
                IntIv dist2_c = norm2(dc);

                IntIv d_dot_vi = dot(d_e, vi_e);
                IntIv d_dot_vj = dot(d_e, vj_e);
                IntIv dist2_mv = dist2_c
                               + scale_int(d_dot_vi, -2) * IntIv(-ru, ru)
                               + scale_int(d_dot_vj,  2) * IntIv(-rv, rv);
                if (dist2_mv.lo > four_r2_hi) { l_dist++; continue; }

                // 3. Doubly-critical orthogonality tests (direct + MVF)
                if (!d_dot_vi.contains_zero() || !d_dot_vj.contains_zero()) { l_dc++; continue; }
                IntIv f1c = dot(dc, vic);
                IntIv df1_du = dot(d_e, ai_e) - norm2(vi_e);
                IntIv df1_dv = dot(vj_e, vi_e);
                IntIv f1_mv = f1c + df1_du * IntIv(-ru, ru) + df1_dv * IntIv(-rv, rv);
                if (!f1_mv.contains_zero()) { l_dc++; continue; }

                IntIv f2c = dot(dc, vjc);
                IntIv df2_du = -df1_dv;
                IntIv df2_dv = norm2(vj_e) + dot(d_e, aj_e);
                IntIv f2_mv = f2c + df2_du * IntIv(-ru, ru) + df2_dv * IntIv(-rv, rv);
                if (!f2_mv.contains_zero()) { l_dc++; continue; }

                if (b.depth >= 28) {
                    printf("INT128 DC FAILED at (mi=%d, g=%d, mj=%d) dist2_mv=[%s,%s]\n",
                           mi, g, mj, format_fixed(dist2_mv.lo, 10, false).c_str(),
                           format_fixed(dist2_mv.hi, 10, true).c_str());
                    ok.store(false, std::memory_order_relaxed);
                    break;
                }

                // Split normalized-wider dimension (so u and v split evenly in original [0,1] coords)
                i64 du_norm = (b.u1 - b.u0) << si.e_shift;
                i64 dv_norm = (b.v1 - b.v0) << sj.e_shift;
                if (du_norm >= dv_norm) {
                    i64 um = (b.u0 + b.u1) >> 1;
                    stk.push_back({b.u0, um, b.v0, b.v1, b.depth + 1});
                    stk.push_back({um, b.u1, b.v0, b.v1, b.depth + 1});
                } else {
                    i64 vm = (b.v0 + b.v1) >> 1;
                    stk.push_back({b.u0, b.u1, b.v0, vm, b.depth + 1});
                    stk.push_back({b.u0, b.u1, vm, b.v1, b.depth + 1});
                }
            }
            cnt_tot += l_tot; cnt_arc += l_arc; cnt_dist += l_dist; cnt_dc += l_dc;
        }
        total_boxes = cnt_tot; by_arc = cnt_arc; by_dist = cnt_dist; by_dc = cnt_dc;
        return ok.load();
    }

    // [4/4] Rigorous pure-integer trefoil topology certification
    bool certify_trefoil_topology(int cross_mi, int cross_g, int cross_mj,
                                  const IntIv& u_a_iv, const IntIv& u_b_iv,
                                  const IntIv& v_a_iv, const IntIv& v_b_iv) const {
        verify_require(cross_g == 3);
        // Step 1: Planar immersion + planar curvature kappa_2d upper bound
        i64 min_v2d_sq = LIM;
        i64 max_k2d_sq = 0;
        for (int m = 0; m < K; ++m) {
            const PolySegI& seg = segs[m];
            i64 step = seg.t_max_raw() >> 6; // 64 exact dyadic subintervals
            for (int r = 0; r < 64; ++r) {
                IntIv I((i64)r * step, (i64)(r + 1) * step);
                Vec3I pe, ve, ae;
                seg.eval_centered(I, pe, ve, ae);
                IntIv v2d = sqr(ve.x) + sqr(ve.y);
                if (v2d.lo <= 0) { printf("INT128 TOPO FAIL: v2d can vanish at seg %d\n", m); return false; }
                if (v2d.lo < min_v2d_sq) min_v2d_sq = v2d.lo;
                IntIv cross2d = ve.x * ae.y - ve.y * ae.x;
                IntIv k2d_sq = sqr(cross2d) / (v2d * sqr(v2d));
                if (k2d_sq.hi > max_k2d_sq) max_k2d_sq = k2d_sq.hi;
            }
        }
        i64 k2d_max = sqrt_ceil(max_k2d_sq);
        i64 safe_3d_arc = (PI_IV / IntIv::exact_raw(k2d_max)).lo;
        printf("  [TOPO] min ||v_2d||^2 >= %s, max kappa_2d <= %s, safe 3D-arc < %s\n",
               format_fixed(min_v2d_sq, 6, false).c_str(),
               format_fixed(k2d_max, 6, true).c_str(),
               format_fixed(safe_3d_arc, 6, false).c_str());

        // Step 2: Unique transverse over-crossing inside exact dyadic box B* = [t_ua, t_ub] x [t_va, t_vb]
        const PolySegI& s1 = all_segs[0][cross_mi];
        const PolySegI& s2 = all_segs[cross_g][cross_mj];
        // Convert u_a..v_b in [0,1] into exact scaled t coordinates [0, t_max]
        i64 t_ua = u_a_iv.lo >> s1.e_shift;
        i64 t_ub = u_b_iv.hi >> s1.e_shift;
        i64 t_va = v_a_iv.lo >> s2.e_shift;
        i64 t_vb = v_b_iv.hi >> s2.e_shift;
        verify_require(0 <= t_ua && t_ua < t_ub && t_ub <= s1.t_max_raw());
        verify_require(0 <= t_va && t_va < t_vb && t_vb <= s2.t_max_raw());

        IntIv Ib(t_ua, t_ub), Jb(t_va, t_vb);
        Vec3I p1e, v1e, a1e, p2e, v2e, a2e;
        s1.eval_centered(Ib, p1e, v1e, a1e);
        s2.eval_centered(Jb, p2e, v2e, a2e);

        IntIv dz = p1e.z - p2e.z;
        if (dz.lo <= 0) { printf("INT128 TOPO FAIL: dz <= 0\n"); return false; }

        IntIv detJ = -(v1e.x * v2e.y - v1e.y * v2e.x);
        if (detJ.contains_zero()) { printf("INT128 TOPO FAIL: detJ contains 0\n"); return false; }

        // Pure integer preconditioner M ~ inv(J_mid) + certified invertibility det(M) != 0
        Vec3I v1c = s1.eval_v(IntIv::exact_raw(Ib.mid()));
        Vec3I v2c = s2.eval_v(IntIv::exact_raw(Jb.mid()));
        i64 j11 = v1c.x.mid(), j12 = -v2c.x.mid(), j21 = v1c.y.mid(), j22 = -v2c.y.mid();
        i64 detc = floor_shr52((i128)j11 * j22 - (i128)j12 * j21);
        verify_require(detc != 0);
        // Scale M by 1 (or 1/4 if detc is small) so entries stay well within LIM!
        IntIv M11 = IntIv::exact_raw(div_floor( j22, detc));
        IntIv M12 = IntIv::exact_raw(div_floor(-j12, detc));
        IntIv M21 = IntIv::exact_raw(div_floor(-j21, detc));
        IntIv M22 = IntIv::exact_raw(div_floor( j11, detc));
        IntIv detM = M11 * M22 - M12 * M21;
        if (detM.contains_zero()) { printf("INT128 TOPO FAIL: M not invertible\n"); return false; }

        auto eval_F = [&](const IntIv& uI, const IntIv& vI) -> std::pair<IntIv, IntIv> {
            Vec3I p1, v1, a1, p2, v2, a2;
            s1.eval_centered(uI, p1, v1, a1);
            s2.eval_centered(vI, p2, v2, a2);
            IntIv fx = p1.x - p2.x, fy = p1.y - p2.y;
            return {M11 * fx + M12 * fy, M21 * fx + M22 * fy};
        };
        auto [F1_L, _1] = eval_F(IntIv::exact_raw(t_ua), Jb);
        auto [F1_R, _2] = eval_F(IntIv::exact_raw(t_ub), Jb);
        auto [_3, F2_B] = eval_F(Ib, IntIv::exact_raw(t_va));
        auto [_4, F2_T] = eval_F(Ib, IntIv::exact_raw(t_vb));
        if (!(F1_L.hi < 0 && F1_R.lo > 0 && F2_B.hi < 0 && F2_T.lo > 0)) {
            printf("INT128 TOPO FAIL: Poincare-Miranda failed\n");
            return false;
        }
        printf("  [TOPO] Crossing box B* on (0,%d)x(%d,%d) CERTIFIED:\n", cross_mi, cross_g, cross_mj);
        printf("         dz in [%s, %s] > 0, detJ in [%s, %s] != 0, Poincare-Miranda PASSED!\n",
               format_fixed(dz.lo, 6, false).c_str(), format_fixed(dz.hi, 6, true).c_str(),
               format_fixed(detJ.lo, 6, false).c_str(), format_fixed(detJ.hi, 6, true).c_str());

        // Step 3: Certify ZERO extraneous xy-crossings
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
            const PolySegI& si = all_segs[0][mi];
            const PolySegI& sj = all_segs[g][mj];
            bool is_cross_pair = (mi == cross_mi && g == cross_g && mj == cross_mj);

            struct Box { i64 u0, u1, v0, v1; int depth; };
            std::vector<Box> stk;
            stk.push_back({0, si.t_max_raw(), 0, sj.t_max_raw(), 0});
            long long l_cnt = 0;

            while (!stk.empty()) {
                Box b = stk.back(); stk.pop_back();
                l_cnt++;
                if (is_cross_pair && b.u0 >= t_ua && b.u1 <= t_ub && b.v0 >= t_va && b.v1 <= t_vb) continue;

                IntIv pos_i = arclength_pos(0, mi, b.u0, b.u1);
                IntIv pos_j = arclength_pos(g, mj, b.v0, b.v1);
                IntIv diff_s = pos_j - pos_i;
                i64 alo = diff_s.lo < 0 ? -diff_s.lo : diff_s.lo;
                i64 ahi = diff_s.hi < 0 ? -diff_s.hi : diff_s.hi;
                i64 max_abs = alo > ahi ? alo : ahi;
                i64 min_abs = diff_s.contains_zero() ? 0 : (alo < ahi ? alo : ahi);
                i64 wrap_max = check_i64((i128)L_tot.hi - min_abs);
                if (max_abs < safe_3d_arc || wrap_max < safe_3d_arc) continue;

                Vec3I pi_e, vi_e, ai_e, pj_e, vj_e, aj_e;
                si.eval_centered(IntIv(b.u0, b.u1), pi_e, vi_e, ai_e);
                sj.eval_centered(IntIv(b.v0, b.v1), pj_e, vj_e, aj_e);
                IntIv dxy2 = sqr(pj_e.x - pi_e.x) + sqr(pj_e.y - pi_e.y);
                if (dxy2.lo > 0) continue;

                if (b.depth >= 26) {
                    printf("INT128 TOPO FAIL: uncertified xy-overlap at (0,%d)x(%d,%d)\n", mi, g, mj);
                    ok.store(false, std::memory_order_relaxed);
                    break;
                }
                i64 du_norm = (b.u1 - b.u0) << si.e_shift;
                i64 dv_norm = (b.v1 - b.v0) << sj.e_shift;
                if (du_norm >= dv_norm) {
                    i64 um = (b.u0 + b.u1) >> 1;
                    stk.push_back({b.u0, um, b.v0, b.v1, b.depth + 1});
                    stk.push_back({um, b.u1, b.v0, b.v1, b.depth + 1});
                } else {
                    i64 vm = (b.v0 + b.v1) >> 1;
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
    const char* path = "/Users/arceniy/workspaces/tao-constants/work/22c-trefoil/kink_smooth_K98.txt";
    const char* r_str = "0.99999999275";
    int cross_mi = 52, cross_g = 3, cross_mj = 52;
    const char* ua_s = "0.022"; const char* ub_s = "0.032";
    const char* va_s = "0.022"; const char* vb_s = "0.032";

    for (int i = 1; i < argc; ++i) {
        if (!strcmp(argv[i], "--file") && i + 1 < argc) path = argv[++i];
        else if (!strcmp(argv[i], "--r") && i + 1 < argc) r_str = argv[++i];
        else if (!strcmp(argv[i], "--cross") && i + 7 < argc) {
            cross_mi = atoi(argv[++i]); cross_g = atoi(argv[++i]); cross_mj = atoi(argv[++i]);
            ua_s = argv[++i]; ub_s = argv[++i]; va_s = argv[++i]; vb_s = argv[++i];
        }
    }

    auto t0 = std::chrono::steady_clock::now();
    IntIv r_cert = parse_decimal_iv(r_str);
    CertifiedCurveInt cc;
    cc.load(path);

    printf("=== PURE EXACT-INTEGER (__int128, ZERO-FLOAT) TREFOIL VERIFIER ===\n");
    printf("Curve: %s (degree=%d, K=%d Bezier segments per 1/6, D3 symmetry)\n", path, cc.deg, cc.K);
    printf("Target r_cert in [%s, %s]\n",
           format_fixed(r_cert.lo, 12, false).c_str(), format_fixed(r_cert.hi, 12, true).c_str());

    cc.certify_arclength(8);
    auto t1 = std::chrono::steady_clock::now();
    printf("[1/4] ARCLENGTH CERTIFIED in %lld ms:\n",
           (long long)std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count());
    printf("      L in [%s, %s]\n",
           format_fixed(cc.L_tot.lo, 12, false).c_str(), format_fixed(cc.L_tot.hi, 12, true).c_str());

    int k_boxes = 0; i64 max_k2_hi = 0;
    bool k_ok = cc.certify_curvature(r_cert, k_boxes, max_k2_hi);
    auto t2 = std::chrono::steady_clock::now();
    printf("[2/4] CURVATURE (kappa <= 1/r_cert): %s in %lld ms (%d boxes, max_k_hi <= %s)\n",
           k_ok ? "PASSED" : "FAILED",
           (long long)std::chrono::duration_cast<std::chrono::milliseconds>(t2 - t1).count(),
           k_boxes, format_fixed(sqrt_ceil(max_k2_hi), 12, true).c_str());
    if (!k_ok) return 1;

    long long dc_tot = 0, dc_arc = 0, dc_dist = 0, dc_orth = 0;
    bool dc_ok = cc.certify_doubly_critical(r_cert, dc_tot, dc_arc, dc_dist, dc_orth);
    auto t3 = std::chrono::steady_clock::now();
    printf("[3/4] DOUBLY-CRITICAL DISTANCE (>= 2*r_cert): %s in %lld ms\n",
           dc_ok ? "PASSED" : "FAILED",
           (long long)std::chrono::duration_cast<std::chrono::milliseconds>(t3 - t2).count());
    printf("      total_boxes=%lld (arc=%lld, dist=%lld, non_dc=%lld)\n", dc_tot, dc_arc, dc_dist, dc_orth);
    if (!dc_ok) return 1;

    bool topo_ok = cc.certify_trefoil_topology(cross_mi, cross_g, cross_mj,
                                               parse_decimal_iv(ua_s), parse_decimal_iv(ub_s),
                                               parse_decimal_iv(va_s), parse_decimal_iv(vb_s));
    auto t4 = std::chrono::steady_clock::now();
    printf("[4/4] TREFOIL TOPOLOGY (3-crossing alternating diagram): %s in %lld ms\n",
           topo_ok ? "PASSED" : "FAILED",
           (long long)std::chrono::duration_cast<std::chrono::milliseconds>(t4 - t3).count());
    if (!topo_ok) return 1;

    IntIv rop = cc.L_tot / r_cert;
    printf("\n==================================================================\n");
    printf("ALL 4 PURE-INTEGER (__int128) CERTIFICATES PASSED in %lld ms total!\n",
           (long long)std::chrono::duration_cast<std::chrono::milliseconds>(t4 - t0).count());
    printf("CERTIFIED UPPER BOUND:  C_22c <= L(3_1) <= %s\n", format_fixed(rop.hi, 10, true).c_str());
    printf("==================================================================\n");
    return 0;
}
