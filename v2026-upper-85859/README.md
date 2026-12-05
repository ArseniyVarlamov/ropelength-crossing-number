# Asymptotic Ropelength Upper Bound (C_22a <= 8.5859)

Preprint (`preprint/main.pdf`) and standalone exact integer/rational verifier (`verify_upper_bound_85859.py`) by Arseniy Varlamov.

Under the unit tube-radius convention, the paper proves the asymptotic upper bound over an explicit sequence of unit-thickness single-component closed-braid knots K_R (R -> infinity):

- Theorem 1.1:
  limsup_{R -> infinity} Rop(K_R) / C(K_R)^(3/4) <= 85859/10000 = 8.5859
  (so C_22a <= 8.5859, or C_22a^(diam) <= 4.29295 under the unit-diameter convention).

This is an asymptotic existence theorem. No single finite knot witness with coordinates below 9.6803 is extracted here.

## Files

- `verify_upper_bound_85859.py`: standalone Python 3 standard-library verifier using outward-rounded integer interval arithmetic at scale D = 10^30, exact Fraction arithmetic, 2nd-order 2D jets (Jet2), 4th-order 1D Taylor series (Taylor4), and explicit `require(...)` checks active under `-O` (zero floating-point proof decisions).
- `upper_bound_85859_certificate.json`: recorded output (`status: "PASS"`, runtime ~167 s on one core, certifying `Vol(Omega_eta) <= 2.6040804`, `H(B_{lambda,eta}) >= 0.4665370`, `C_hex <= 8.585887 < 8.5859`).
- `preprint/main.tex`, `preprint/refs.bib`, `preprint/main.pdf`: LaTeX source, bibliography, and compiled preprint.
- `SHA256SUMS`: SHA-256 checksums for all files in this directory.

## Reproduce

```bash
python3 -O verify_upper_bound_85859.py --output upper_bound_85859_certificate.json
shasum -a 256 -c SHA256SUMS
```

Compile the preprint:

```bash
cd preprint
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## License

The verification code is under the Apache License 2.0 (see `../LICENSE`). The preprint (`preprint/main.tex`, `preprint/main.pdf`) is not covered by this license.
