# A two-link bound for the Brown–Erdős–Sós (7,4)-problem

Peiwei Wu and Qian Peng · December 11, 2026

[Read the preprint](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Exact verifier](verify.py)

For a triple system in which every four distinct edges span at least eight vertices, the asymptotic upper coefficient of the edge count is at most $p_*/6<0.067256054115$. The same limsup applies to linear and unrestricted systems. The bound lowers the June 2026 coefficient $2/27$ by approximately 9.2043%. Whether the extremal number is $o(n^2)$ remains open. [Gishboliner and Solymosi](https://arxiv.org/abs/2606.25931)

The proof bounds common neighbors in the union of two link matchings. A sampled vertex partition allows a weighted comparison of covered and uncovered shadow pairs. Section 5 gives the finite bound with explicit constants. The appendices list all 38 forbidden types and explicit linear examples for every finite lower bound on 7 through 25 vertices.

## Verification

Run in the repository root with Python 3.12. The verifier uses only the standard library. Each command ends with `PASS` on success.

```sh
OMP_NUM_THREADS=1 python3.12 -I -B verify.py
OMP_NUM_THREADS=1 python3.12 -O -I -B verify.py
```

The verifier enumerates the 52,360 labelled four-edge families on seven points, checks their stabilizers and the 70 labelled cubic duals, evaluates the finite upper bounds, and tests the printed witnesses. It checks the coefficient by rational enclosures and tests the local and partition identities on finite systems. The proof for arbitrary orders and the choice of sample are in the manuscript. Add `--catalog` to print each orbit representative and its size.

## Build and integrity

```sh
shasum -a 256 -c SHA256SUMS.txt
tectonic paper/main.tex
```

The manifest records every distributed file except itself. Check it against the supplied files before rebuilding the PDF.

## Authors

- Peiwei Wu. [ORCID](https://orcid.org/0009-0008-3096-1669)
- Qian Peng, corresponding author. [Email](mailto:qianpeng@student.unimelb.edu.au) · [ORCID](https://orcid.org/0009-0009-2486-2485)

The manuscript and accompanying text are licensed under CC BY 4.0. The Python code is licensed under MIT. [License terms](LICENSE)
