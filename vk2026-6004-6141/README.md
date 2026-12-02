# Uniform and Asymptotic Ropelength Lower Bounds (6.004 / 6.1410)

Joint preprint by Arseniy Varlamov and Alexander R. Klotz (`preprint/main.pdf`) and standalone exact integer/rational verifier (`verify_ropelength_6004_6141.py`).

Under the unit tube-radius convention, the paper proves three lower bounds for every knot and finite link K with minimum crossing number C = C(K), without external small-crossing ropelength bounds beyond classical Fary-Milnor and Fenchel (L >= 4*pi):

- Theorem 1.1 (uniform, all knots and finite links):
  Rop(K) >= (1501/250) C(K)^(3/4) = 6.004 C(K)^(3/4)
- Theorem 1.2 (single-term explicit asymptotic, all knots and finite links):
  Rop(K) >= (307/50) C(K)^(3/4) - (263/500) C(K)^(1/2) = 6.140 C(K)^(3/4) - 0.526 C(K)^(1/2)
- Theorem 1.3 (explicit three-power bound, all knots and finite links):
  Rop(K) >= (6141/1000) C(K)^(3/4) - (1391/25000) C(K)^(1/2) - (7353/2500) C(K)^(1/4) = 6.1410 C(K)^(3/4) - 0.05564 C(K)^(1/2) - 2.9412 C(K)^(1/4)

## Files

- `verify_ropelength_6004_6141.py`: standalone Python 3 stdlib verifier using outward-rounded integer interval arithmetic at scale D = 10^50 (local scale 10^220 for exact Gaussian ball moments), no floating-point proof decisions, explicit `require(...)` checks active under `-O`.
- `ropelength_6004_6141_certificate.json`: recorded output (`status: "PASS"`, runtime ~163 s on one core).
- `preprint/main.tex`, `preprint/refs.bib`, `preprint/main.pdf`: LaTeX source, bibliography, and compiled 23-page preprint.
- `SHA256SUMS`: SHA-256 checksums for all files in this directory.

## Reproduce

```bash
python3 -O verify_ropelength_6004_6141.py --output ropelength_6004_6141_certificate.json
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
