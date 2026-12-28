module

public import PFive.Graph

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s m C : Finset V} {A : V → J → Prop}

def Covers (A : V → J → Prop) (m : Finset V) (j : J) := ∀ x ∈ m, A x j

def Block (G : SimpleGraph V) (s m : Finset V) (A : V → J → Prop) : Prop :=
  ModuleOn G s m ∧ ∀ j x, x ∈ m → A x j → ∀ y, y ∈ s → y ∉ m →
    A y j → G.Adj x y → Covers A m j

theorem complementBlock (h : Uniform G s A) (ms : m ⊆ s) (md : ModuleOn G s m)
    {a : V} (ha : a ∈ m) : Block G s (part Gᶜ m a) A := by
  let B := part Gᶜ m a
  have sub : B ⊆ m := filter_subset _ _
  have adj (z) (hz : z ∈ m) (nz : z ∉ B) (x) (hx : x ∈ B) : G.Adj z x := by
    by_contra e
    exact nz (part_step hx hz (show Gᶜ.Adj x z from
      ⟨by rintro rfl; contradiction, fun ex => e ex.symm⟩))
  have md' : ModuleOn G s B := by
    intro z hz nz x hx y hy zx
    by_cases zm : z ∈ m
    · exact adj z zm nz y hy
    exact md z hz zm x (sub hx) y (sub hy) zx
  refine ⟨md', ?_⟩
  intro j x hx ax y hy ny ay xy
  have same (u) (hu : u ∈ B) (v) (hv : v ∈ B) (uv : Gᶜ.Adj u v)
      (au : A u j) : A v j := by
    have yu := md' y hy ny x hx u hu xy.symm
    have yv := md' y hy ny x hx v hv xy.symm
    by_contra av
    exact uv.2 (h j y hy ay u (ms (sub hu)) au yu v (ms (sub hv)) av yv.symm).symm
  have prop (v) (hv : v ∈ B) : A v j ↔ A a j := by
    refine part_induct (P := fun u => A u j ↔ A a j) ha Iff.rfl ?_ hv
    intro u hu ih w hw uw
    have hw' := part_step hu hw uw
    exact Iff.trans ⟨same w hw' u hu uw.symm, same u hu w hw' uw⟩ ih
  exact fun v hv => (prop v hv).mpr ((prop x hx).mp ax)

theorem union_cliques {n : Finset V} (hm : ModuleOn G s m) (hn : ModuleOn G s n)
    (_ms : m ⊆ s) (ns : n ⊆ s) (cm : Clique G m) (cn : Clique G n)
    {x} (xm : x ∈ m) (xn : x ∈ n) :
    ModuleOn G s (m ∪ n) ∧ Clique G (m ∪ n) := by
  constructor
  · intro z hz nz u hu v hv zu
    have zm : z ∉ m := fun h => nz (mem_union_left _ h)
    have zn : z ∉ n := fun h => nz (mem_union_right _ h)
    have zx : G.Adj z x := (mem_union.mp hu).elim (fun h => hm z hz zm u h x xm zu)
      (fun h => hn z hz zn u h x xn zu)
    exact (mem_union.mp hv).elim (fun h => hm z hz zm x xm v h zx)
      (fun h => hn z hz zn x xn v h zx)
  · intro u hu v hv ne
    by_cases um : u ∈ m
    · by_cases vm : v ∈ m
      · exact cm u um v vm ne
      have vn := (mem_union.mp hv).resolve_left vm
      exact (hm v (ns vn) vm x xm u um (cn v vn x xn (by grind))).symm
    have un := (mem_union.mp hu).resolve_left um
    exact (mem_union.mp hv).elim
      (fun vm => hm u (ns un) um x xm v vm (cn u un x xn (by grind)))
      (fun vn => cn u un v vn ne)

/-- A proper module can be contracted unless the graph is complete
or each label usable along an edge already covers the whole graph. -/
theorem decomposition (h : Uniform G s A) :
    Clique G s ∨ (∀ j x, x ∈ s → A x j → ∀ y, y ∈ s → A y j →
      G.Adj x y → Covers A s j) ∨
    ∃ m, m ⊂ s ∧ 1 < m.card ∧ Block G s m A := by
  by_cases cs : Clique G s
  · exact .inl cs
  right
  by_cases all : ∀ n, n ⊂ s → ModuleOn G s n → Clique G n
  · by_cases small : ∀ n, n ⊂ s → ModuleOn G s n → n.card ≤ 1
    · left
      intro j x hx ax y hy ay e
      let D := part G (s.filter fun v => A v j) x
      have xd : x ∈ D := root_mem (mem_filter.mpr ⟨hx,ax⟩)
      have yd : y ∈ D := part_step xd (mem_filter.mpr ⟨hy,ay⟩) e
      have ds : D ⊆ s := (filter_subset _ _).trans (filter_subset _ _)
      have sd : s ⊆ D := by
        by_contra ns
        exact e.ne (card_le_one.mp (small D ⟨ds,ns⟩ (components_iff.mp h j x hx ax)) x xd y yd)
      exact fun v hv => (mem_filter.mp (mem_filter.mp (sd hv)).1).2
    right
    push Not at small
    obtain ⟨n, ns, nd, nc⟩ := small
    let family := s.powerset.filter (ModuleOn G s)
    have nf : n ∈ family := mem_filter.mpr ⟨mem_powerset.mpr ns.1,nd⟩
    obtain ⟨m, hm, maxm⟩ := exists_max_image (family.filter (Clique G)) Finset.card
      ⟨n,mem_filter.mpr ⟨nf,all n ns nd⟩⟩
    obtain ⟨mf, mc⟩ := mem_filter.mp hm
    obtain ⟨mp, md⟩ := mem_filter.mp mf
    have ms := mem_powerset.mp mp
    refine ⟨m, ⟨ms,fun sm => cs (mc.sub sm)⟩,
      nc.trans_le (maxm n (mem_filter.mpr ⟨nf,all n ns nd⟩)),md,?_⟩
    intro j x hx ax y hy ny ay xy
    let D := part G (s.filter fun v => A v j) x
    have xd : x ∈ D := root_mem (mem_filter.mpr ⟨ms hx,ax⟩)
    have yd : y ∈ D := part_step xd (mem_filter.mpr ⟨hy,ay⟩) xy
    have ds : D ⊆ s := (filter_subset _ _).trans (filter_subset _ _)
    by_cases sd : s ⊆ D
    · exact fun v hv => (mem_filter.mp (mem_filter.mp (sd (ms hv))).1).2
    have dd := components_iff.mp h j x (ms hx) ax
    obtain ⟨ud,uc⟩ := union_cliques md dd ms ds mc (all D ⟨ds,sd⟩ dd) hx xd
    have lt : m ⊂ m ∪ D := ⟨subset_union_left, fun sub => ny (sub (mem_union_right _ yd))⟩
    exact False.elim ((card_lt_card lt).not_ge (maxm _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_powerset.mpr (union_subset ms ds),ud⟩,uc⟩)))
  right
  unfold Clique at all
  push Not at all
  obtain ⟨n, ns, nd, a, ha, b, hb, ne, ab⟩ := all
  have as' : a ∈ part Gᶜ n a := root_mem ha
  have bs : b ∈ part Gᶜ n a := part_step as' hb ⟨ne,ab⟩
  exact ⟨part Gᶜ n a,Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) ns,
    lt_of_not_ge fun le => ne (card_le_one.mp le a as' b bs), complementBlock h ns.1 nd ha⟩
end PFive
