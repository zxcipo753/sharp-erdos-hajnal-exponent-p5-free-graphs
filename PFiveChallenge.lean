module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Choose.Cast

/-!
# The sharp Erdős–Hajnal exponent for the five-vertex path

Peiwei Wu, Qian Peng. The first six statements follow the paper in order.
The last three make inducedness, the unit bound and attainment explicit.
All graph bounds on coloring assume that the graph itself excludes induced P₅.
The Boolean flag appears only in the logarithmic parameter.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace PFive

section Graph
variable {V : Type} (G : SimpleGraph V)

/-- A clique is a set of pairwise adjacent distinct vertices. The empty set qualifies. -/
def Clique (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y

/-- A stable set spans no edges. This includes the empty set. -/
def Stable (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y

/-- For a subset m of s, every vertex of s outside m sees all of m or none of it.
The applications below take m to be a component inside s. -/
def ModuleOn (s m : Finset V) : Prop :=
  ∀ z ∈ s, z ∉ m → ∀ x ∈ m, ∀ y ∈ m, G.Adj z x → G.Adj z y

/-- Reachability from a by zero or more edges whose endpoints lie in s.
A path of length zero is allowed even before restricting the root to s. -/
def Component (s : Finset V) (a : V) (x : V) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ s ∧ v ∈ s ∧ G.Adj u v) a x

/-- The component rooted at a in the graph induced on s, for a in s. -/
def part (s : Finset V) (a : V) := s.filter (Component G s a)

variable {G}

/-- Exclusion of an induced path on five vertices in the displayed order.
The four edges and six nonedges force distinctness in a simple graph. -/
def Free (G : SimpleGraph V) : Prop :=
  ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
    ¬ G.Adj a c → ¬ G.Adj a d → ¬ G.Adj a e → ¬ G.Adj b d →
    ¬ G.Adj b e → ¬ G.Adj c e → False

/-- The nonneighbors of i in s, including i itself if it belongs to s. -/
def row (G : SimpleGraph V) (s : Finset V) (i : V) :=
  s.filter fun x => ¬ G.Adj i x

end Graph

section Incidence
variable {V J : Type} [Fintype V] [Fintype J]

/-- Label j is available to at least one member of S. -/
def hits (A : V → J → Prop) (S : Finset V) (j : J) : Prop :=
  ∃ i ∈ S, A i j

end Incidence

section Supports
variable {V J : Type} [Fintype J]

/-- Total budget of the labels meeting C, counting each such label once. -/
def available (A : V → J → Prop) (c : J → ℝ) (C : Finset V) :=
  ∑ j, if hits A C j then c j else 0

/-- Every clique inside s has demand at most the budget of the labels it meets. -/
def Cut (G : SimpleGraph V) (s : Finset V) (A : V → J → Prop)
    (d : V → ℝ) (c : J → ℝ) :=
  ∀ C ⊆ s, Clique G C → ∑ v ∈ C, d v ≤ available A c C

end Supports

section Weights
variable {V : Type}

/-- Maximum b-weight of a subset of s satisfying P, with zero adjoined.
For cliques and stable sets the empty set already contributes zero. -/
def peak (s : Finset V) (P : Finset V → Prop) (b : V → ℝ) :=
  (insert 0 ((s.powerset.filter P).image fun C => ∑ v ∈ C, b v)).max'
    (insert_nonempty _ _)

variable [Fintype V]

/-- Total weight assigned to subsets containing v. -/
def cover (l : Finset V → ℝ) (v : V) := ∑ I, if v ∈ I then l I else 0

/-- A fractional coloring on s. All weights are nonnegative.
Only stable subsets of s may have nonzero weight. -/
structure Coloring (G : SimpleGraph V) (s : Finset V) (l : Finset V → ℝ) : Prop where
  nn : ∀ I, 0 ≤ l I
  valid : ∀ I, l I ≠ 0 → I ⊆ s ∧ Stable G I

/-- Some fractional coloring has cost exactly t and covers at least
the demand b at every vertex of s. -/
def Can (G : SimpleGraph V) (s : Finset V) (b : V → ℝ) (t : ℝ) :=
  ∃ l, Coloring G s l ∧ (∑ I, l I) = t ∧ ∀ v ∈ s, b v ≤ cover l v

/-- Maximum total b-weight of a clique. -/
def omegaWeight (G : SimpleGraph V) (b : V → ℝ) := peak univ (Clique G) b

/-- Maximum total a-weight of a stable set. -/
def alphaWeight (G : SimpleGraph V) (a : V → ℝ) := peak univ (Stable G) a

/-- Stability number, expressed as a real via unit weights. -/
def alpha (G : SimpleGraph V) := alphaWeight G (fun _ => 1)

/-- Clique number, expressed as a real via unit weights. -/
def omega (G : SimpleGraph V) := omegaWeight G (fun _ => 1)

/-- Size of a largest clique or stable set. -/
def hom (G : SimpleGraph V) := max (alpha G) (omega G)

/-- Attainable costs of fractional colorings with unit demand at every vertex. -/
def costs (G : SimpleGraph V) :=
  {t : ℝ | Can G univ (fun _ => 1) t}

/-- Fractional chromatic number, defined by the infimum of attainable costs. -/
def chiF (G : SimpleGraph V) := sInf (costs G)

end Weights

open Real

/-- Values of log h divided by log order for graphs of order at least two.
The flag selects whether to test G directly (false) or reindex by Gᶜ (true).
Complementation preserves order and h, which makes the sets of ratios equal. -/
def ratios (complement : Bool) : Set ℝ :=
  {x | ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
    2 ≤ Fintype.card V ∧ Free (if complement then Gᶜ else G) ∧
    x = log (hom G) / log (Fintype.card V)}

/-- The Erdős–Hajnal exponent as the real infimum of the indicated ratios. -/
def exponent (complement : Bool) : ℝ := sInf (ratios complement)

section Main
variable {V : Type} {G : SimpleGraph V} [Fintype V]

/-- Theorem 1.1. For nonnegative b there is a fractional coloring covering
each bᵥ² at cost at most the square of the maximum clique weight.
The corresponding weighted inequality holds for every nonnegative a. -/
theorem coloring (free : Free G) (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) :
    (∃ l, Coloring G univ l ∧ (∀ v, b v ^ 2 ≤ cover l v) ∧
      (∑ I, l I) ≤ omegaWeight G b ^ 2) ∧
    ∀ a : V → ℝ, (∀ v, 0 ≤ a v) →
      ∑ v, a v * b v ^ 2 ≤ alphaWeight G a * omegaWeight G b ^ 2 := by sorry

end Main

/-- Theorem 1.2. The infimum is one third in either indexing of the ratios.
For each k at least twelve there is an example of the specified order and bound.
Given a real d with 0 ≤ d < 2 and a real threshold, there is a nonempty graph
for which both ratios exceed that threshold. -/
theorem sharp :
    (exponent false = 1/3 ∧ exponent true = 1/3) ∧
    (∀ k : ℕ, 12 ≤ k → ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
      Free G ∧ Fintype.card V = 256*k*2^(3*k) ∧ hom G ≤ (512:ℝ)*k*2^k) ∧
    (∀ d : ℝ, 0 ≤ d → d < 2 → ∀ B : ℝ,
      ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
        1 ≤ Fintype.card V ∧ Free G ∧
        B < (Fintype.card V:ℝ) / (alpha G * omega G ^ d) ∧
        B < chiF G / omega G ^ d) := by sorry

section Allocation
variable {V J : Type} {G : SimpleGraph V} [Fintype V]

/-- Lemma 2.1. The component and clique conditions give one supported allocation
on s, exact in every row and within each label budget on every clique. -/
theorem allocation [Fintype J] (s : Finset V) (A : V → J → Prop)
    (d : V → ℝ) (c : J → ℝ)
    (modules : ∀ j a, a ∈ s → A a j → ModuleOn G s (part G (s.filter fun v => A v j) a))
    (hd : ∀ v ∈ s, 0 ≤ d v) (hc : ∀ j, 0 ≤ c j) (cut : Cut G s A d c) :
    ∃ x : V → J → ℝ, (∀ v ∈ s, ∀ j, 0 ≤ x v j) ∧ (∀ v ∈ s, ∀ j, ¬ A v j → x v j = 0) ∧
      (∀ v ∈ s, ∑ j, x v j = d v) ∧
      (∀ C ⊆ s, Clique G C → ∀ j, ∑ v ∈ C, x v j ≤ c j) := by sorry

end Allocation

section Supplies
variable {V J : Type} [Fintype V] [Fintype J]

/-- Lemma 2.2. The Hall inequalities suffice for divisible supplies.
Allowed shipments meet every demand exactly and respect all capacities. -/
theorem divisible (r : V → ℝ) (c : J → ℝ) (A : V → J → Prop)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hall : ∀ S, ∑ i ∈ S, r i ≤ ∑ j with hits A S j, c j) :
    ∃ t : V → J → ℝ, (∀ i j, 0 ≤ t i j) ∧ (∀ i j, ¬ A i j → t i j = 0) ∧
      (∀ i, ∑ j, t i j = r i) ∧ (∀ j, ∑ i, t i j ≤ c j) := by sorry

end Supplies

section Rows
variable {V : Type} {G : SimpleGraph V} {C : Finset V}

/-- Lemma 3.1. For two vertices of a clique, possibly equal, each component
of the row intersection inside s is a module of the first row. -/
theorem row_modules (h : Free G) (q : Clique G C) {i j : V} (hi : i ∈ C) (hj : j ∈ C)
    (s : Finset V) (a : V) (ha : a ∈ row G s i) (ja : ¬ G.Adj j a) :
    ModuleOn G (row G s i) (part G (row G (row G s i) j) a) := by sorry

end Rows

/-- Lemma 4.1. For each k at least twelve there exists a triangle-free graph
on (2^k)² vertices in which every stable set has size strictly below 256 k 2^k. -/
theorem ramsey (k : ℕ) (hk : 12 ≤ k) :
    ∃ T : SimpleGraph (Fin ((2 ^ k)^2)),
      (∀ S, Clique T S → S.card ≤ 2) ∧ (∀ S, Stable T S → S.card < 256 * k * 2 ^ k) := by sorry

/-- Inducedness in §1. The forbidden pattern is equivalent to excluding
such a path on five explicitly distinct vertices. -/
theorem free_iff {V : Type} (G : SimpleGraph V) :
    Free G ↔ ¬ ∃ a b c d e, [a,b,c,d,e].Nodup ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj a e ∧
      ¬ G.Adj b d ∧ ¬ G.Adj b e ∧ ¬ G.Adj c e := by sorry

section Unit
variable {V : Type} {G : SimpleGraph V} [Fintype V]

/-- The unit-weight inequality after Theorem 1.1, including order zero. -/
theorem unit_bound (h : Free G) : (Fintype.card V : ℝ) ≤ alpha G * omega G ^ 2 := by sorry

end Unit

section Minimum
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The fractional minimum in §1 is attained and is at most
the square of the clique number. -/
theorem min_cost (h : Free G) :
    chiF G ∈ costs G ∧ chiF G ≤ omega G ^ 2 := by sorry

end Minimum

end PFive
