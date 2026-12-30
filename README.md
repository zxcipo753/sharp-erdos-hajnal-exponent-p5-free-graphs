# The sharp Erdős–Hajnal exponent for the five-vertex path

Peiwei Wu and Qian Peng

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

Section 4 also gives the same orders with the smaller bound $32k\,2^k$ for every integer $k\geq 1$. The sharp power leaves room for logarithmic factors.

The refined weighted bound in Section 3 gives
$|V(G)|\leq (\alpha(G)-1)\omega(G)^2+\omega(G)$
for unit weights.

## Relation to integral coloring

Peng and Wu's [companion paper, Theorem 1.1](https://doi.org/10.5281/zenodo.25694271) gives integral multicolorings from prescribed square lists for nonnegative integer weights. Scaling and taking a limit gives the fractional conclusion of Theorem 1.1 here. This paper gives a direct real-weight proof, determines the Erdős–Hajnal exponent and explains how to recover the weighted bound from that exponent. Its fractional construction carries no integrality guarantee.

## Reading the proof

- Section 2 shows how to split vertex demands among labels while respecting every clique budget. A four-vertex path explains the need for the module hypothesis.
- Section 3 applies this lemma on the sets of nonneighbors of vertices of a maximum-weight clique. The same set of missed vertices indexes two sums in the coverage estimate. The section characterizes the exact coverages that can be prescribed universally on one chosen maximum-weight clique and gives the equality cases of the weighted inequality.
- Section 4 proves the triangle-free graph estimate and balances the clique and stability numbers by replacing vertices with stable sets.
- Section 5 uses lexicographic products to recover the two-weight inequality from the unweighted exponent.

## Reproduction

The original release date is December 28, 2026. This local revision (1.0.2) preserves the six numbered statements. It adds the results on clique coverages, equality, stronger finite bounds and the product criterion. The supplied PDF was typeset directly using the original PDF fonts and pages as a basis. The source includes its bibliography. An independent build from the revised LaTeX source may paginate differently.

Check the files listed in the manifest and run the finite tests from this directory.

```sh
shasum -a 256 -c SHA256SUMS.txt
OMP_NUM_THREADS=1 python3 -B verify.py
```

The Python program uses only the standard library. Run with assertions enabled. It needs no input files or network access. A successful run prints `Exact arithmetic checks passed.` followed by counters and exits with status zero.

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

The coloring tests use selected rational inputs. For each resulting certificate the program checks stability, total cost and all vertex coverages directly from its final stable sets. There are 1,754 outer tests in the census, five tests on a 16-vertex graph and 43 boundary cases. The run checks 9,544 certificates computed by the memoized coloring routine, including recursive subproblems. Separate tests on split graphs check 914 feasible prescriptions, of which 785 have unused clique capacity. The cuts exclude 192 further targets.

For the refined inequality, the program checks every maximizing clique on sample weight pairs for each eligible graph, including weights with zeros. It checks 107,687 cases and separately tests the equality criterion for the original inequality.

Further tests cover 32,768 supply instances, 48 tight module allocations, all 1,024 labeled five-vertex graphs, the six-vertex obstruction, a polynomial identity for the coverage estimate, the local lemma constants and three small stable blow-ups. The program does not construct the large random examples. The inductions for arbitrary order, the probability argument and the limiting calculation are proved in the manuscript.

## Lean 4 companion

The [proof archive](p5-erdos-hajnal-lean4.tar.gz) covers the two numbered theorems and four numbered lemmas unconditionally with the original parameters. In particular, the probability argument formalizes the Boolean events required for the graph construction. The additional results of this revision have proofs in the manuscript only.

The Lean sources, proof export and checker logs are unchanged from the [archived release](https://doi.org/10.5281/zenodo.25694498). The recorded checks cover 65 roots with dependencies confined to `propext`, `Classical.choice` and `Quot.sound`. The scope note and manuscript digest identify the present text. The replay configuration no longer fixes machine-specific settings. No new build or kernel run was performed for this revision.

Extract the archive beside `main.tex`. The theorem map is in `LEAN_BUNDLE/SCOPE.md` and the verification instructions are in `LEAN_BUNDLE/README.md`.

## Citation

[CITATION.cff](CITATION.cff) gives the preferred manuscript citation and the metadata for the accompanying code. The [Zenodo concept record](https://doi.org/10.5281/zenodo.25693307) links the public releases. [SHA256SUMS.txt](SHA256SUMS.txt) covers the PDF, source, program, guide, both metadata files and proof archive. A copy of the manifest distributed alongside the portable package also covers that package. A copy of the manifest distributed alongside the portable package also covers that package.
