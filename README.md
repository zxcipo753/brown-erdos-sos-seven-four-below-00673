# Shadow densities and improved bounds for the Brown–Erdős–Sós (k+3,k)-problem

Peiwei Wu and Qian Peng · Release 2.0.0 · 2026-12-11

Qian Peng is the corresponding author. [Email](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Python verifier](verify.py)

Let $b_k=\limsup_{n\to\infty} f_k(n)/n^2$, where $f_k(n)$ is the maximum number of triples on $n$ vertices such that every $k$ distinct triples span at least $k+4$ vertices. Write $b_k^{\mathrm{lin}}$ for the coefficient under the additional condition that distinct triples meet in at most one vertex.

| Forbidden configuration | Upper bound for all simple triple systems |
| --- | --- |
| $(7,4)$ | $b_4=b_4^{\mathrm{lin}}\le 1/18$ |
| $(8,5)$ | $b_5=b_5^{\mathrm{lin}}\le 1/12-\epsilon_5/6$, with $\epsilon_5>0$ explicit |
| $(9,6)$ | $b_6\le 2/23$ |
| $(k+3,k)$ for fixed $k\ge6$, $r=k-1$ | $b_k\le \dfrac19\left(\dfrac{r-1}{r}-\dfrac{4(r-3)}{r(r-1)(7r-12)}\right)$ |

For four edges, the bound improves the June 2026 linear coefficient $2/27$ by 25%. In a linear shadow, color each covered pair by its completing vertex. If the oriented reciprocal count in these matchings is $o(n^3)$, every cut-limit graphon is at most $1/2$ almost everywhere. This count vanishes for a linear $(7,4)$-free system. At shadow density $1/3$, the only possible limit has three equal parts, zero density within parts and density $1/2$ across them. Whether free systems can realize this limit remains open. [Gishboliner and Solymosi](https://arxiv.org/abs/2606.25931)

For five edges, the Ruzsa–Szemerédi $(6,3)$ theorem allows the deletion of $o(n^2)$ triples to obtain a linear system. At the putative limiting shadow density $1/2$, counting triangles at sails gives $3/32$, whereas the constant graphon gives $1/8$. Section 5 gives the quantitative gap. For larger $k$, changing the root of a projected tree forces vertices into components with a smaller edge-to-vertex ratio.

The sharp four-edge linearization bound, all 38 forbidden isomorphism types, and finite extremal examples are included. For $n=7,\ldots,15$ the unrestricted and linear maxima both equal $3,4,6,7,9,12,13,15,18$, respectively. The conjecture $b_k=0$ remains open for each $k\ge4$.

## Verification

Run both commands from the repository root with Python 3.12. The verifier uses only the standard library and prints `PASS` on success.

~~~sh
OMP_NUM_THREADS=1 python3.12 -I -B verify.py
OMP_NUM_THREADS=1 python3.12 -O -I -B verify.py
~~~

The script exhausts the 52,360 labelled four-edge families on seven vertices, checks the 38 orbits and their stabilizers, tests all 70 labelled cubic duals in the ten-point upper bound, and verifies every finite witness. Add `--catalog` to print each representative and orbit size.

Exact rational calculations check the coefficients, the sail triangle deficit, and the constants in the recurrence for $\epsilon_5$. Finite tests cover split vertex atoms in the rectangle inequality, closure after changing roots, diamond extraction and all 243 assignments of three root colors to the three tree shapes on five vertices. The manuscript proves the assertions for arbitrary orders, the graphon limit passages and the energy bound for the partition recurrence.

## Build and integrity

~~~sh
shasum -a 256 -c SHA256SUMS.txt
tectonic --keep-logs paper/main.tex
~~~

The manifest covers the distributed PDF, LaTeX source, verifier, README, citation and deposit metadata, and license. Check it against the supplied files before rebuilding the PDF.

The manuscript and accompanying text are licensed under CC BY 4.0. The Python code is licensed under MIT. [License terms](LICENSE)
