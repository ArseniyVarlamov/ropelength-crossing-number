# Ropelength and crossing number: computer check

## Latest upper bound (8.5859 asymptotic, Varlamov)

See [`v2026-upper-85859/`](v2026-upper-85859/) for the 2026 preprint and standalone exact integer/rational verifier proving the asymptotic upper bound `C_22a <= 85859/10000 = 8.5859` (unit tube-radius convention) over an explicit sequence of single-component closed-braid knots via hexagonal spheromak flux-tube realization and the slice-Bennequin inequality.

## Latest lower bound (6.004 uniform / 6.1410 asymptotic, Varlamov & Klotz)

See [`vk2026-6004-6141/`](vk2026-6004-6141/) for the 2026 joint preprint and standalone 50-digit exact integer interval verifier proving `Rop(K) >= 6.004 C(K)^(3/4)` uniformly for all knots and finite links (along with `6.140 C^(3/4) - 0.526 C^(1/2)` and `6.1410 C^(3/4) - 0.05564 C^(1/2) - 2.9412 C^(1/4)`).

## Earlier lower bound (2.124, Varlamov)

This program checks the rational inequalities in the paper
"A lower bound for ropelength in terms of crossing number" by Arseniy Varlamov (`paper.pdf`).
The paper proves L >= 2.124 C^(3/4) for every knot and link, where L is the ropelength (thickness measured as a radius) and C is the crossing number.

## Run

```
python3 -B verify.py
```

Python 3 standard library only, and every decision uses exact fractions. The run takes well under a second.
It prints `PASS` and writes the results to `certificate.json`.

## What is not checked

The geometric lemmas and the integration argument are proved in the paper, not here.
Section 6 of the paper lists exactly what the program checks.

## License

The code is under the Apache License 2.0, see `LICENSE`. The paper (`paper.pdf`) is not covered by this license.
