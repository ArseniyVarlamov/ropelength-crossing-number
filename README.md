# Ropelength and crossing number: papers, certificates, and verifiers

This repository archives preprints, explicit geometric data, certificates, and zero-float verifiers for ropelength constants (unit tube-radius convention).

## Alternating knot lower bound (C_22b >= sqrt(2), Varlamov)

See [`v2026-22b-sqrt2/`](v2026-22b-sqrt2/) for the 18-page pure-geometry preprint proving `R(K) >= sqrt(2) * alpha(K)` for every nontrivial knot `K`, and hence `R(K) >= sqrt(2) * (c(K) + 2)` (`C_22b >= sqrt(2) ~ 1.41421356`) for every nontrivial alternating knot (prime or composite), together with numerical sanity-check scripts.

## Certified finite-knot upper bound for C_22a (<= 9.3405, Varlamov)

See [`v2026-22a-finite-knot/`](v2026-22a-finite-knot/) for an explicit 89,908-vertex hexagonal-crystal closed-braid embedding of `T(169,337)`, a 6-page preprint, and a standalone Python 3 standard-library exact-integer verifier (zero floating-point proof decisions, ~9 seconds) certifying both `C(K) >= 56,449` via the slice-Bennequin inequality and smooth `C^{1,1}` inscribed-arc thickness `tau(gamma) >= 1.000002`, proving `C_22a <= 18681/2000 = 9.3405`.

## Certified smooth trefoil upper bound for C_22c (<= 32.7429351547, Varlamov)

See [`v2026-22c-trefoil/`](v2026-22c-trefoil/) for an explicit `D_3`-symmetric `C^{1,1}` piecewise-cubic trefoil curve (116 cubic Bezier segments per fundamental domain, 19 KB), a self-contained preprint, and a standalone zero-float `__int128` C++17 verifier (zero floating-point instructions in ARM64 disassembly, <2 seconds single-threaded, cross-validated box-for-box against an independent IEEE-754 outward-rounded verifier) proving `C_22c <= Rop(3_1) <= 32.7429351547`.

## Asymptotic upper bound for C_22a (8.5859, Varlamov)

See [`v2026-upper-85859/`](v2026-upper-85859/) for the preprint and standalone exact integer/rational verifier proving the asymptotic upper bound `C_22a <= 85859/10000 = 8.5859` over an explicit sequence of single-component closed-braid knots via hexagonal spheromak flux-tube realization and the slice-Bennequin inequality.

## Uniform and asymptotic lower bound for C_22a (6.004 / 6.1410, Varlamov & Klotz)

See [`vk2026-6004-6141/`](vk2026-6004-6141/) for the joint preprint and standalone 50-digit exact integer interval verifier proving `Rop(K) >= 6.004 C(K)^(3/4)` uniformly for all knots and finite links (along with `6.140 C^(3/4) - 0.526 C^(1/2)` and `6.1410 C^(3/4) - 0.05564 C^(1/2) - 2.9412 C^(1/4)`).

## Earlier lower bound (2.124, Varlamov)

The top-level `verify.py` checks the rational inequalities in "A lower bound for ropelength in terms of crossing number" (`paper.pdf`), proving `L >= 2.124 C^(3/4)` for every knot and link. Run `python3 -B verify.py` (Python 3 stdlib only, exact fractions).

## License

Code is under the Apache License 2.0 (see `LICENSE`). Preprint PDFs and LaTeX sources are not covered by this license.
