# Shadow densities and improved bounds for the Brown–Erdős–Sós (k+3,k)-problem

Peiwei Wu and Qian Peng · Release 3.0.0 · 2026-12-11

Qian Peng is the corresponding author. [Email](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Core verifier](verify.py) · [Extended tripartite & template verifier](verify_tripartite_and_templates.py)

Let $b_k=\limsup_{n\to\infty} f_k(n)/n^2$, where $f_k(n)$ is the maximum number of triples on $n$ vertices such that every $k$ distinct triples span at least $k+4$ vertices. Write $b_k^{\mathrm{lin}}$ for the coefficient under the additional condition that distinct triples meet in at most one vertex.

| Forbidden configuration | Upper bound for all simple triple systems |
| --- | --- |
| $(7,4)$ | $b_4=b_4^{\mathrm{lin}}\le 1/18$ |
| $(8,5)$ | $b_5=b_5^{\mathrm{lin}}\le 1/12-\epsilon_5/6$ ($\epsilon_5>0$ explicit); tripartite $\le 5/63$ |
| $(9,6)$ | $b_6=b_6^{\mathrm{lin}}\le 6/71$ |
| $(10,7)$ | $b_7\le 13/144$ |
| $(11,8)$ | $b_8\le 4/43$ |
| $(k+3,k)$ for fixed $k\ge7$, $r=k-1$ | $b_k\le \dfrac{r^2-2r+2}{9(r^2-r+2)}$ |

For four edges, the bound improves the June 2026 linear coefficient $2/27$ by 25%. Every cut-limit graphon of linear $(7,4)$-free shadows satisfies $W\le 1/2$ almost everywhere, and at shadow density $1/3$ the unique limit is balanced complete tripartite with cross-density $1/2$. For five edges, Ruzsa–Szemerédi diamond removal gives $b_5=b_5^{\mathrm{lin}}<1/12$ with an explicit positive gap, and $5/63$ for tripartite systems. For six edges, diamond removal yields $b_6=b_6^{\mathrm{lin}}$ and bounded-multiplicity isolated flags protected by forbidden six-edge prisms give $b_6\le 6/71$. For every fixed $k\ge7$, exact component-size deficit accounting across root changes gives $b_k\le (r^2-2r+2)/(9(r^2-r+2))$, with finite 8,019-template refinement giving $b_8\le 4/43$.

The sharp four-edge linearization bound, all 38 forbidden $(7,4)$ isomorphism types, exact unrestricted and linear extrema $f_4(n)=f_4^{\mathrm{lin}}(n)=3,4,6,7,9,12,13,15,18$ for $n=7,\ldots,15$, and exact balanced tripartite maxima $F(N)=6,12,16,22,30,42$ for $N=3,\ldots,8$ (including a zero-deficit $N=8$ extremizer with 42 triples and 91 loose triangles) are included. The conjecture $b_k=0$ remains open for each $k\ge4$.

## Verification

Run both verifiers from the repository root with Python 3.12 (standard library only, zero bare `assert` statements, byte-identical output ending in `PASS`):

```sh
OMP_NUM_THREADS=1 python3.12 -I -B verify.py
OMP_NUM_THREADS=1 python3.12 -O -I -B verify.py
OMP_NUM_THREADS=1 python3.12 -I -B verify_tripartite_and_templates.py
OMP_NUM_THREADS=1 python3.12 -O -I -B verify_tripartite_and_templates.py
```

## Build and integrity

```sh
shasum -a 256 -c SHA256SUMS.txt
tectonic --keep-logs paper/main.tex
```

The manuscript and accompanying text are licensed under CC BY 4.0. The Python code is licensed under MIT. See [LICENSE](LICENSE).
