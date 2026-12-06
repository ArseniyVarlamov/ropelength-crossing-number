# Linear Ropelength Lower Bound for Alternating Knots (C_22b >= sqrt(2))

This directory contains the preprint and supporting computational sanity checks for the lower bound

R(K) >= sqrt(2) * alpha(K)

for every nontrivial knot K (unit tube-radius convention), where alpha(K) is the arc index. For every nontrivial alternating knot K (prime or composite), Morton-Beltrami (1998) and Cromwell (1998) give alpha(K) >= c(K) + 2, yielding

R(K) >= sqrt(2) * (c(K) + 2) > 1.41421356 * c(K) + 2.828427

and therefore C_22b >= sqrt(2).

The proof is completely analytic and requires no computer assistance. The Python scripts in `checks/` provide independent numerical sanity checks of the 3D open-book collapse pipeline and the combinatorial lemmas in Appendix A.

## Contents

- `preprint/main.pdf`: 18-page self-contained preprint with two independent proofs (Bipartite 2-Comb Open-Book Collapse and Collar-Strip Polar Special-Cord via Diao-Morton) and TikZ figures.
- `preprint/main.tex`, `preprint/refs.bib`: LaTeX source and bibliography.
- `checks/verify_3d_openbook.py`, `checks/test_bipartite_grid.py`, `checks/stress_test_flat_conflicts.py`: End-to-end 3D numerical sanity checks of Proof 1 across 7 knot types with Wirtinger determinant matching.
- `checks/test_polar_cord.py`, `checks/test_collar_grouped.py`, `checks/test_grouped_bundles.py`: Randomized combinatorial verification of the Polar Special-Cord Lemma and Proof 2.
- `SHA256SUMS`: SHA-256 checksums of all archived files.

## Running the sanity checks

```bash
cd checks
python3 verify_3d_openbook.py
python3 test_polar_cord.py
python3 test_collar_grouped.py
```
