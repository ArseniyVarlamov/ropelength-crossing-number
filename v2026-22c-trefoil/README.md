# Rigorously Certified Smooth C^{1,1} Trefoil Upper Bound for C_22c (<= 32.7429351547)

This directory contains an explicit D_3-symmetric C^{1,1} piecewise-cubic trefoil curve, two independent zero-dependency C++17 interval verifiers, and a self-contained preprint proving the first rigorously certified tight upper bound on the minimum ropelength of a nontrivial knot (unit tube-radius convention):

C_22c <= Rop(3_1) <= 32.7429351547.

The certified curve uses K = 116 cubic Bezier segments per 1/6 fundamental domain (696 segments total, 19 KB) with multiplicity-2 curvature discontinuities matching the Przybyl-Pieranski kappa = 1 contact arc. It achieves arclength L(gamma) in [32.742935121773, 32.742935121949] and certified thickness tau(gamma) >= 0.9999999990, landing within 6.55e-7 (2.0 parts in 10^8) of Przybyl and Pieranski's uncertified 200,640-vertex polygonal estimate (32.7429345) using 288x fewer geometric elements.

## Zero-Float Verification

The primary verifier (`verify_int128.cpp`) uses pure 128-bit integer fixed-point interval arithmetic (scale 2^52) with exact floor/ceil directed rounding, runtime-checked integer square roots, unconditional runtime checks (never stripped by `-DNDEBUG`), and zero floating-point types or rounding-mode directives. ARM64 disassembly (`objdump -d`) of the single-threaded `-O2` binary confirms zero scalar floating-point instructions (`fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt`, `fmadd`, `fcmp`).

The secondary verifier (`verify_cert.cpp`) implements independent IEEE-754 outward-rounded interval arithmetic (`-fno-fast-math -ffp-contract=off`, no `fesetround`) and matches `verify_int128.cpp` box-for-box (676 curvature boxes, 1,372,142 doubly-critical boxes, 80,788 planar exclusion boxes).

## Contents

- `prox_cubic_final.txt`: Champion D_3 C^{1,1} piecewise-cubic trefoil curve (K = 116, certified <= 32.7429351547).
- `kink_smooth_K98.txt`: Earlier K = 98 cubic trefoil curve (certified <= 32.7429355737).
- `prox_quintic_v2.txt`: Degree-5 quintic kink B-spline trefoil curve (K = 69, certified <= 32.7429356202).
- `verify_int128.cpp`: Standalone zero-float `__int128` C++17 verifier (zero external libraries).
- `verify_cert.cpp`: Independent IEEE-754 outward-rounded C++17 verifier.
- `preprint/main.pdf`, `preprint/main.tex`: Self-contained preprint and LaTeX source.
- `SHA256SUMS`: SHA-256 checksums of all archived files.

## Independent Verification

Requires only a C++17 compiler (runs in under 2 seconds single-threaded):

```bash
clang++ -O2 -DNDEBUG -Wall -Wextra -Werror -std=c++17 verify_int128.cpp -Wno-unknown-pragmas -o verify_int128
./verify_int128 --file prox_cubic_final.txt --r 0.9999999990 --cross 58 3 58 0.520 0.540 0.520 0.540
```

Negative sensitivity control (raising `r` by 7e-10 must fail):

```bash
./verify_int128 --file prox_cubic_final.txt --r 0.9999999997 --cross 58 3 58 0.520 0.540 0.520 0.540
```
