# The sharp Erdős–Hajnal exponent for the five-vertex path

**Peiwei Wu and [Qian Peng](https://orcid.org/0009-0009-2486-2485)**

Sole corresponding author — Qian Peng

[Preprint v1.0.1](https://doi.org/10.5281/zenodo.25694498) · [All versions](https://doi.org/10.5281/zenodo.25693307) · [Challenge](PFiveChallenge.lean) · [Solution](PFiveSolution.lean) · [Comparison](comparator.json)

How large a clique or stable set must an $n$-vertex graph contain if it has no induced five-vertex path? For finite simple graphs in this class and $n\ge 1$, the answer is at least $n^{1/3}$. The exponent is sharp.

Write $\alpha$ for the stability number, $\omega$ for the clique number and $h=\max(\alpha,\omega)$. The lower bound follows from

$$
n \le \alpha(G)\,\omega(G)^2 \le h(G)^3.
$$

The first bound depends asymmetrically on $\alpha$ and $\omega$. The second uses only their maximum. The coloring result behind them is **fractional**. It assigns nonnegative real weights to stable sets.

## Relation to previous bounds

[Nguyen, Scott and Seymour](https://doi.org/10.1112/plms.70133) established that some positive exponent works for $P_5$. For extremal graph theorists studying induced subgraphs, the remaining question was the largest possible power. The cubic bound above and the example family below give $1/3$ for $P_5$ and its complement. The examples rule out every larger exponent even with a fixed positive prefactor.

For specialists in fractional coloring of hereditary graph classes, the question is how the cost grows with clique number. [Nguyen, Theorems 1.4 and 1.7](https://arxiv.org/abs/2510.05724v3) gave $n\le\alpha\omega^d$ and $\chi_f\le\omega^d$ for some absolute $d$. He suggested $d=2$ after Theorem 1.4. Here both bounds hold with power two and coefficient one. For each $0\le d<2$ and fixed positive multiplier, one graph violates both proposed bounds with that power and multiplier.

[Chen, Wu and Xu, Theorem 1.2](https://arxiv.org/abs/2612.22449v2) give an integral multicoloring for nonnegative integer demands $w$ when both $P_5$ and $C_5$ are excluded. With $b_v=\sqrt{w_v}$ the same numerical bound $\omega_b^2$ applies here to fractional cost, allowing induced five-cycles and arbitrary nonnegative real demands. These comparisons concern the statements. Novelty and priority are unknown.

## Scope and a counterexample

The coloring and order inequalities require **$G$ itself to have no induced $P_5$**. Induced five-cycles are allowed. Testing only the complement of $G$ fails.

For example, take the triangle-free graph $T$ from Lemma 4.1 with $k=16$. It has $2^{32}$ vertices, $\omega(T)\le 2$ and $\alpha(T)<256\cdot16\cdot2^{16}=2^{28}$. The complement of $T$ has no stable triple, so it cannot contain an induced $P_5$. Yet $\alpha(T)\omega(T)^2<2^{30}<2^{32}$. Summing unit coverages over all vertices would require fractional cost at least $2^{32}/\alpha(T)>16$, whereas $\omega(T)^2\le 4$. This calculation is an informal consequence of the selected lemma.

The Boolean in `PFive.ratios` concerns a different expression. It tests `Free G` at `false` and `Free Gᶜ` at `true`. Replacing $G$ by $G^c$ exchanges $\alpha$ and $\omega$ while preserving $h$ and the order. Thus `PFive.complement_ratios` identifies the two sets of logarithmic ratios. This explains both flags in `PFive.sharp`. Its examples and unboundedness witnesses all satisfy `Free G`.

### Distinguishing the integral coloring project

[Peng and Wu's separate integral coloring project](https://doi.org/10.5281/zenodo.25704293) treats prescribed lists for integer weights and ordinary $\chi(G)\le\omega(G)^2$. This repository makes no integral coloring claim. Its unit-demand coloring bound concerns $\chi_f$, the minimum fractional cost.

Both developments use the namespace `PFive`. The statements `row_modules`, `ramsey` and `free_iff` agree, and `PFive/Bounds.lean` is identical. The name `PFive.sharp` has different meanings. In the integral project it gives lower examples for ordinary $\chi$. In [this configuration](comparator.json) it gives the two exponent equalities, an explicit family and simultaneous bounds on two ratios. The two projects use separate Lean environments. No import or dependency here selects the integral project.

The comparison also excludes any improvement of $512k\,2^k$ to $256k\,2^k$ in the family bound, the paper's $C_5$ discussion and exact $C_5$ exponent question, and the general Erdős–Hajnal conjecture. The companion Python program `verify.py`, its census and tables through order seven, and its certificate tests are separate computations. The Lean proofs use none of their outputs.

## What the nine declarations say

The first six entries of [the configuration](comparator.json) follow the numbered statements of the [paper](https://doi.org/10.5281/zenodo.25694498). Three more expose the induced-path convention and the unit-weight consequences. All names below belong to `PFive`.

### 1. Weighted fractional coloring · Theorem 1.1

[`coloring`](PFive/Color.lean#L132) takes a finite simple graph with `Free G` and any nonnegative real vertex weights $b$. Let $\omega_b$ and $\alpha_a$ be the largest total $b$-weight of a clique and $a$-weight of a stable set, respectively. Both families include the empty set. One assignment of nonnegative real weights $\lambda_I$ to stable sets satisfies

$$
\sum_{I\ni v}\lambda_I\ge b_v^2\quad\text{for every }v,\qquad
\sum_I\lambda_I\le \omega_b(G)^2.
$$

The [definition of `Coloring`](PFiveChallenge.lean#L105) takes `l : Finset V → ℝ`. It requires `0 ≤ l I` for every subset and forces zero weight on unstable sets. Coverage may split across several stable sets. There is no requirement to select whole colors or assign a single color to each vertex.

For every nonnegative real vector $a$, the theorem also gives $\sum_v a_v b_v^2\le\alpha_a(G)\omega_b(G)^2$. Zero weights and the empty graph are allowed. The inserted zero in `peak` agrees with the weight of the empty set, as [`peak_max`](PFive/Color.lean#L16) confirms.

### 2. Sharpness · Theorem 1.2

[`sharp`](PFive/Sharp.lean#L108) gives $c_*(P_5)=c_*(\overline{P_5})=1/3$. Each exponent is the infimum of $\log h(G)/\log n$ over graphs of order $n\ge2$ excluding the indicated induced graph. For every integer $k\ge12$ there is an induced-$P_5$-free graph with

$$
n=256k\,2^{3k},\qquad h(G)\le512k\,2^k.
$$

For every real $0\le d<2$ and every real threshold $B$, **one nonempty induced-$P_5$-free graph** satisfies both

$$
\frac{n}{\alpha(G)\omega(G)^d}>B,\qquad
\frac{\chi_f(G)}{\omega(G)^d}>B.
$$

Here $\chi_f$ is the infimum of attainable fractional coloring costs with coverage at least one at every vertex. The witness may depend on $d$ and $B$. Both denominators are positive because a singleton is a clique and a stable set. For every $\varepsilon>0$, [`near`](PFive/Exponent.lean#L63) supplies a ratio below $1/3+\varepsilon$. There is no assertion that a finite graph attains the exponent infimum.

### 3–6. Supporting lemmas

| Lemma | Statement |
| --- | --- |
| 2.1 · [`allocation`](PFive/Allocation.lean#L66) | Fix any induced vertex set $s$ in a finite graph, finitely many labels, a relation of availability, nonnegative real demands on $s$ and nonnegative label budgets. Each component of each label's support in $s$ must be a module in $s$. Each clique in $s$ must have demand within the sum of the budgets of labels meeting it. A single nonnegative allocation on $s$ uses only available labels, meets every row demand exactly and respects each label's budget on every clique. Values outside $s$ are unconstrained. |
| 2.2 · [`divisible`](PFive/Flow.lean#L24) | Given finite recipient and supplier types, nonnegative real demands and capacities, and allowed pairs, require every recipient subset's demand to fit the total capacity of its neighboring suppliers. Nonnegative shipments, zero on forbidden pairs, meet each demand exactly within supplier capacities. Empty types are allowed. |
| 3.1 · [`row_modules`](PFive/Graph.lean#L103) | Assume `Free G`. Pick any clique and two of its vertices $i,j$, possibly equal. Within a finite set $s$, row $B_i$ consists of the nonneighbors of $i$, including $i$ if present. For any root in $B_i\cap B_j$, its component there is a module in $B_i$. Every vertex in the row outside that component sees all or none of it. The ambient type can be infinite. |
| 4.1 · [`ramsey`](PFive/Ramsey.lean#L109) | For each natural $k\ge12$, some simple graph on `Fin ((2 ^ k)^2)` has no clique of size three and every stable set has size strictly below $256k\,2^k$. This supplies the graph used before taking a complement and blowing up vertices. |

In Lemmas 2.1 and 3.1 the full finite vertex set recovers the paper's formulation. The component predicate uses reachability by edges within the indicated subset. The root belongs to the subset. The allocation and supply lemmas require no forbidden-path hypothesis.

### 7–9. Interpretation and unit weights

- [`free_iff`](PFive.lean#L12) identifies `Free` on any simple graph with the absence of five **distinct** vertices having exactly the four consecutive edges of the path. The four required edges and six excluded edges force distinctness.
- [`unit_bound`](PFive/Examples.lean#L95) gives $n\le\alpha(G)\omega(G)^2$ under `Free G`. The cubic inequality follows by bounding each factor by $h$. Lean takes finite vertex types in `Type` and casts cardinalities to real numbers for comparisons with weights.
- [`min_cost`](PFive/Sharp.lean#L18) proves that $\chi_f(G)$ belongs to the set of achievable costs and is at most $\omega(G)^2$ under the same hypothesis. Both unit statements include order zero, where cost zero suffices.

## How the Lean proof works

1. [Flow](PFive/Flow.lean) treats a divisible version of [Hall's neighborhood condition](https://doi.org/10.1112/jlms/s1-10.37.26) by minimizing squared shortfalls on a compact feasible set. A positive maximum shortfall would give a set of recipients violating a Hall cut. Using [the decomposition lemma](PFive/Blocks.lean#L72), [Allocation](PFive/Allocation.lean) contracts one module at a time, using the maximum local clique deficit as the representative's demand. [Contract](PFive/Contract.lean) combines allocations, including zero deficit, and [Plan](PFive/Plan.lean) scales surplus down to exact demands.
2. [Graph](PFive/Graph.lean) adapts the component observation of [Chen, Wu and Xu, Lemma 3.5](https://arxiv.org/abs/2612.22449v2). A failure of uniform adjacency along an edge would exhibit an induced path. [Color](PFive/Color.lean) takes the positive-weight part of a maximum-weight clique. Replacing clique vertices gives the cuts needed for allocation in each row. For each ordered pair $(i,j)$, recursion on row $i$ gives a coloring of cost $b_j^2$. Scaling by $b_i/b_j$ and summing gives cost $\omega_b^2$. Cauchy–Schwarz gives the coverage bound after summing over the rows containing the vertex. [Paint](PFive/Paint.lean) handles isolated vertices, padding on the empty set and the weighted sum.
3. [Local](PFive/Local.lean), [Bounds](PFive/Bounds.lean) and [Ramsey](PFive/Ramsey.lean) obtain an explicit estimate at the scale of [Spencer's local-lemma argument](https://doi.org/10.1016/0012-365X%2877%2990044-9). The avoidance lemma treats events fixing a single Boolean value across selected independent coordinates. It checks the product bound for every subset of overlapping events, even one containing the event itself. The stable-set event weight is $\exp(-4kr)$ and its probability bound is $\exp(-6kr)$, where $r=256k\,2^k$. The graph results need no probabilistic hypotheses.
4. [Examples](PFive/Examples.lean) takes complements of triangle-free graphs as suggested by Nguyen. A complement has stability number at most two, so it excludes the path. Replacing each vertex by $r$ independent copies gives order $r(2^k)^2$ and homogeneous size at most $2r$. [Exponent](PFive/Exponent.lean) uses logarithms to obtain the upper estimates approaching $1/3$ and the cubic bound for the lower estimate. [Sharp](PFive/Sharp.lean) proves attainment of fractional cost by compactness. Before the blow-up, $n\le\alpha\chi_f$ transfers the first strict ratio bound to the second on the same graph.

## Repository and verification history

- The [proof library](PFive.lean) contains the 15 original modules of the v1.0.1 Lean companion. [`PFiveSolution`](PFiveSolution.lean) publicly imports that library. The standalone [`PFiveChallenge`](PFiveChallenge.lean) imports only Mathlib modules, with concrete definitions and nine deliberate theorem placeholders. The two entry points belong to separate environments.
- [Lake](lakefile.toml) pins Lean 4.35.0 through [`lean-toolchain`](lean-toolchain) and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` through the [manifest](lake-manifest.json). The default targets are `PFive` and `PFiveSolution`. Each treats warnings as errors. Only the separate Challenge target relaxes the warning settings. The archive's non-module `Audit.lean` and `Statements.lean` command files are omitted.
- The [v1.0.1 companion](https://doi.org/10.5281/zenodo.25694498) reports checks of 65 theorem roots and 19,010 exported declarations for the original proof library. Its recorded manuscript digest matches [v1.0.0](https://doi.org/10.5281/zenodo.25693308). The v1.0.1 text adds the formalization note and revises the contributions paragraph. All six numbered results are unchanged.
- **2026-12-28 · Colab High-RAM Linux.** The project reports that `lake --wfail build` and the separate `PFiveChallenge` build passed. The 6-kernel Comparator run (`lake comparator --inadvisably-no-sandbox --config comparator.json --paranoid`) passed with exit code 0. The Solution had zero `sorry` and used only the permitted axioms `propext`, `Quot.sound` and `Classical.choice`. These are project checks. No Palomar submission, approval or registration is claimed.

Peiwei Wu and Qian Peng devised the research program and proof strategy and reviewed and revised the manuscript and formalization scope. The preprint credits Antigravity and Codex for assistance with proof exploration, Lean formalization, verification scripting and drafting. Codex prepared the comparison files and documentation and subsequently checked all nine statements, their definitions and the proof account against the manuscript and companion. No independent human peer review is claimed. [Formalization metadata](formalization.yaml) records the sources, their roles and the review history.

This repository is distributed under the [MIT License](LICENSE).
