# The sharp Erdős–Hajnal exponent for the five-vertex path

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
December 28, 2026 · [Manuscript](main.pdf) · [LaTeX source](main.tex) · [Verification program](verify.py)

Correspondence should be addressed to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

## Results

Every finite simple graph $G$ with no induced five-vertex path satisfies
$|V(G)|\leq\alpha(G)\omega(G)^2$.
Thus every such graph on $n\geq 1$ vertices contains a clique or stable set of size at least $n^{1/3}$.

Theorem 1.1 constructs a fractional coloring for every nonnegative real weight vector $b$. It covers $b_v^2$ at each vertex $v$ and costs at most $\omega_b(G)^2$. The same coloring gives, for every nonnegative real vector $a$,

$$
\sum_{v\in V(G)} a_v b_v^2 \leq \alpha_a(G)\,\omega_b(G)^2,
$$

where $\alpha_a$ is the maximum stable-set weight and $\omega_b$ is the maximum clique weight. With unit demands this gives $\chi_f(G)\leq\omega(G)^2$.

Theorem 1.2 gives $P_5$-free graphs of order $256k\,2^{3k}$ with both clique number and stability number at most $512k\,2^k$ for every integer $k\geq12$. Consequently $c_*(P_5)=c_*(\overline{P_5})=1/3$. The power two in the fractional chromatic bound is also optimal, even allowing a fixed multiplicative constant.

A quadratic bound for ordinary integral coloring of all $P_5$-free graphs, the exact exponent for $C_5$, and the general Erdős–Hajnal conjecture remain open.

## Reading the proof

- Section 2 shows how to split vertex demands among labels while respecting every clique budget. A four-vertex path explains the need for the module hypothesis.
- Section 3 applies this lemma on the sets of nonneighbors of vertices of a maximum-weight clique. The same set of missed vertices indexes two sums in the coverage estimate.
- Section 4 proves the triangle-free graph estimate and balances the clique and stability numbers by replacing vertices with stable sets.

## Reproduction

From this directory, check the six files listed in the checksum manifest before rebuilding the PDF. The compiler may write a new timestamp on each build.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -B verify.py
tectonic main.tex
```

The Python program uses only the standard library. Run with assertions enabled. It needs no input files or network access. A successful run prints `Exact arithmetic checks passed.` followed by counters and exits with status zero. The LaTeX source includes the bibliography and needs no separate bibliography processor.

### What the program checks

The graph census enumerates all 1,253 isomorphism types through order seven. It checks the module property on the rows and independently tests the weighted inequality for all nonnegative real weights on the 873 eligible types. The last column counts pairs of strictly positive vertices of the two normalized weight polytopes.

| Order | All types | Induced-$P_5$-free types | Positive pairs tested |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 0 |
| 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 0 |
| 3 | 4 | 4 | 0 |
| 4 | 11 | 11 | 0 |
| 5 | 34 | 33 | 1 |
| 6 | 156 | 136 | 0 |
| 7 | 1,044 | 685 | 2 |

To see why four pairs suffice, normalize $\alpha_a,\omega_b\leq 1$. Separate maximization of the objective, linear in $a$ and convex in $b$, permits a pair of extreme points. If either vector has a zero coordinate, delete that graph vertex. The smaller graph has already been checked for all feasible weights. At a positive extreme point the tight maximal-set constraints have full rank. The program solves each candidate system by exact rational elimination.

The coloring tests use selected rational inputs. For each resulting certificate the program checks stability, total cost and all vertex coverages directly from its final stable sets. There are 1,754 outer tests in the census, five tests on a 16-vertex graph and 43 boundary cases. Including recursive subproblems, the run checks 16,766 certificates.

Further tests cover 32,768 supply instances, 48 tight module allocations, all 1,024 labeled five-vertex graphs, the six-vertex obstruction, a polynomial identity for the coverage estimate, the local lemma constants and three small stable blow-ups. The program does not construct the large random examples. The inductions for arbitrary order, the probability argument and the limiting calculation are proved in the manuscript.

## Citation

[CITATION.cff](CITATION.cff) gives the preferred manuscript citation and the metadata for the accompanying code. [SHA256SUMS.txt](SHA256SUMS.txt) includes the manuscript, source, program, this guide and both metadata files.


## End-to-End Lean 4 Formalization (`v1.0.1`)

The accompanying archive `p5-erdos-hajnal-lean4-v101.tar.gz` provides an end-to-end Lean 4 formalization covering all six numbered statements of the paper unconditionally (including the variable-form Lovasz local lemma lower bound from scratch) with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), verified by `lake --wfail build`, `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin` (`19,010` exported declarations). See `LEAN_BUNDLE/SCOPE.md` and `LEAN_BUNDLE/README.md` inside the archive for details.

- Zenodo Concept Archive: `https://doi.org/10.5281/zenodo.25693307` (`v1.0.0`: `https://doi.org/10.5281/zenodo.25693308`)
