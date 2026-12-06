# Certified Smooth C^{1,1} Finite-Knot Upper Bound for C_22a (<= 9.3405)

This directory contains an explicit 89,908-vertex hexagonal-crystal closed-braid embedding of T(169,337), a standalone Python 3 standard-library verifier, the C++ optimizer source, and the 6-page preprint proving the unconditional smooth C^{1,1} finite-knot upper bound

C_22a <= 18681 / 2000 = 9.3405

in the unit tube-radius convention.

From the 3D coordinates alone, the verifier checks every topological and geometric step in exact arbitrary-precision integer arithmetic with zero floating-point proof decisions:

- Strict closed-braid monotonicity around the z-axis (braid index n = 170) and regular xy-projection with exact signed writhe wr(beta) = -56,617, giving C(K) >= 56,449 unconditionally by the slice-Bennequin inequality and Seifert's algorithm.
- Inscribed-circular-arc smooth C^{1,1} realization with L(gamma) <= 34,206.541447, minimum curvature radius R_min >= 1.000002, maximum corner shift max(delta_i) <= 0.018422, and 1,360,227 exact integer separating-plane distance certificates plus 539,448 local tangent-integral certificates yielding tau(gamma) >= 1.000002 and ambient isotopy between gamma and the polygon.
- Exact fourth-power integer check L_up^4 < (18681/2000)^4 * tau_lo^4 * C_SB^3 (6-decimal enclosure <= 9.340414, Rawdon polygonal ratio 9.3197 relative to |wr(beta)|^{3/4}).

## Contents

- `hex169_oblate.xyz`: 89,908 exact rational 3D vertices on 10^{-9} Z^3.
- `verify_finite_knot_22a.py`: Standalone Python 3 stdlib exact integer verifier (runs in ~9 seconds).
- `hex169_oblate_cert.json`: Machine-readable verification certificate.
- `init_hex_knot.py`, `tighten_22a_v2.cpp`: Hexagonal-crystal closed-braid initializer and multi-threaded C++17 XPBD tightener.
- `preprint/main.pdf`, `preprint/main.tex`, `preprint/refs.bib`: 6-page self-contained preprint and LaTeX source.
- `SHA256SUMS`: SHA-256 checksums of all archived files.

## Independent Verification

Requires only Python 3 (no third-party packages):

```bash
python3 -O verify_finite_knot_22a.py hex169_oblate.xyz \
    --target 9.3405 --output hex169_oblate_cert.json
```
