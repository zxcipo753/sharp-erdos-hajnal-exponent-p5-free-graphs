module

public import PFive.Flow
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} (G : SimpleGraph V)

def Clique (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y

def Stable (C : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y

def ModuleOn (s m : Finset V) : Prop :=
  ∀ z ∈ s, z ∉ m → ∀ x ∈ m, ∀ y ∈ m, G.Adj z x → G.Adj z y

/-- Edge-local formulation of the component condition. -/
def Uniform (s : Finset V) (A : V → J → Prop) : Prop :=
  ∀ j x, x ∈ s → A x j → ∀ y, y ∈ s → A y j → G.Adj x y →
    ∀ z, z ∈ s → ¬ A z j → G.Adj z x → G.Adj z y

def Component (s : Finset V) (a : V) (x : V) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ s ∧ v ∈ s ∧ G.Adj u v) a x

def part (s : Finset V) (a : V) := s.filter (Component G s a)

variable {G} {s m C : Finset V} {A : V → J → Prop}
theorem Clique.sub (h : Clique G C) (hs : m ⊆ C) : Clique G m :=
  fun x hx y hy => h x (hs hx) y (hs hy)

theorem singleClique (x : V) : Clique G {x} := by
  unfold Clique
  simp

theorem emptyClique : Clique G ∅ := by simp [Clique]

theorem Uniform.sub (h : Uniform G s A) (hs : m ⊆ s) : Uniform G m A :=
  fun j x hx ax y hy ay e z hz => h j x (hs hx) ax y (hs hy) ay e z (hs hz)

theorem root_mem {x : V} (hx : x ∈ s) : x ∈ part G s x :=
  mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩

theorem part_step {a x y : V} (hx : x ∈ part G s a) (hy : y ∈ s)
    (e : G.Adj x y) : y ∈ part G s a :=
  mem_filter.mpr ⟨hy, (mem_filter.mp hx).2.tail ⟨(mem_filter.mp hx).1, hy, e⟩⟩

theorem part_induct {a : V} (_ha : a ∈ s) {P : V → Prop} (base : P a)
    (step : ∀ x, x ∈ part G s a → P x → ∀ y, y ∈ s → G.Adj x y → P y)
    {y : V} (hy : y ∈ part G s a) : P y := by
  have h := (mem_filter.mp hy).2
  clear hy
  induction h with
  | refl => exact base
  | tail h e ih => exact step _ (mem_filter.mpr ⟨e.1,h⟩) ih _ e.2.1 e.2.2

theorem components_iff :
    Uniform G s A ↔ ∀ j a, a ∈ s → A a j →
      ModuleOn G s (part G (s.filter fun v => A v j) a) := by
  constructor
  · intro h j a ha aa z hz out x hx y hy e
    have na : ¬ A z j := fun az => out (part_step hx (mem_filter.mpr ⟨hz, az⟩) e.symm)
    have prop (v) (hv : v ∈ part G (s.filter fun w => A w j) a) :
        G.Adj z v ↔ G.Adj z a := by
      refine part_induct (P := fun u => G.Adj z u ↔ G.Adj z a)
        (mem_filter.mpr ⟨ha, aa⟩) Iff.rfl ?_ hv
      intro u hu ih w hw uw
      obtain ⟨us, au⟩ := mem_filter.mp (mem_filter.mp hu).1
      obtain ⟨ws, aw⟩ := mem_filter.mp hw
      exact Iff.trans ⟨h j w ws aw u us au uw.symm z hz na,
        h j u us au w ws aw uw z hz na⟩ ih
    exact (prop y hy).mpr ((prop x hx).mp e)
  · intro h j x hx ax y hy ay e z hz na zx
    have xx : x ∈ part G (s.filter fun v => A v j) x := root_mem (mem_filter.mpr ⟨hx,ax⟩)
    exact h j x hx ax z hz (fun hz' => na (mem_filter.mp (mem_filter.mp hz').1).2)
      x xx y (part_step xx (mem_filter.mpr ⟨hy, ay⟩) e) zx

/-- An induced path in order. The edge and nonedge clauses force
all five vertices to be distinct, even without extra inequalities. -/
def Free (G : SimpleGraph V) : Prop :=
  ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
    ¬ G.Adj a c → ¬ G.Adj a d → ¬ G.Adj a e → ¬ G.Adj b d →
    ¬ G.Adj b e → ¬ G.Adj c e → False

def row (G : SimpleGraph V) (s : Finset V) (i : V) :=
  s.filter fun x => ¬ G.Adj i x

theorem row_uniform (h : Free G) (q : Clique G C) {i : V} (hi : i ∈ C)
    (s : Finset V) : Uniform G (row G s i) (fun v (j : C) => ¬ G.Adj j v) := by
  intro j z hz jz w hw jw zw y hy jy yz
  have iy := (mem_filter.mp hy).2
  have ne : i ≠ j.val := by intro eq; apply jy; rwa [← eq]
  by_contra yw
  exact h i j y z w (q i hi j j.property ne) (not_not.mp jy) yz zw iy
    (mem_filter.mp hz).2 (mem_filter.mp hw).2 jz jw yw

/-- Lemma 3.1, for every component of the intersection. -/
theorem row_modules (h : Free G) (q : Clique G C) {i j : V} (hi : i ∈ C) (hj : j ∈ C)
    (s : Finset V) (a : V) (ha : a ∈ row G s i) (ja : ¬ G.Adj j a) :
    ModuleOn G (row G s i) (part G (row G (row G s i) j) a) := by
  convert components_iff.mp (row_uniform h q hi s) ⟨j,hj⟩ a ha ja using 2
  ext
  simp [row]
end PFive
