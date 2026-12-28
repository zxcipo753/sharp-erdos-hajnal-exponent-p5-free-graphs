module

public import PFive.Contract

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s m C : Finset V} {A : V → J → Prop}

variable [Fintype V]

theorem plan_exists (s : Finset V) {J : Type} [Fintype J] (A : V → J → Prop)
    (d : V → ℝ) (c : J → ℝ) (h : Uniform G s A) (hd : ∀ v ∈ s, 0 ≤ d v)
    (hc : ∀ j, 0 ≤ c j) (cut : Cut G s A d c) : ∃ x, Plan G s A d c x := by
  induction s using Finset.strongInductionOn generalizing J d with
  | _ s ih =>
    by_cases cs : Clique G s
    · exact completePlan cs hd hc cut
    have pick : ∃ m, m ⊆ s ∧ 1 < m.card ∧ Block G s m A ∧
        (m ⊂ s ∨ (∀ j x, x ∈ m → A x j → ∀ y, y ∈ m → A y j → G.Adj x y → Covers A m j)) := by
      rcases decomposition h with cl|thin|⟨m,ms,mc,bl⟩
      · contradiction
      · have sc : 1 < s.card := lt_of_not_ge fun le =>
          cs (fun x hx y hy ne => (ne (card_le_one.mp le x hx y hy)).elim)
        exact ⟨s,Subset.refl _,sc,⟨fun _ hz nz => (nz hz).elim,
          fun _ _ _ _ _ hy ny => (ny hy).elim⟩,.inr thin⟩
      exact ⟨m,ms.1,mc,bl,.inl ms⟩
    obtain ⟨m,ms,mc,bl,kind⟩ := pick
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < m.card)
    let f (D : Finset V) := (∑ v ∈ D, d v) - available A (localCap A m c) D
    let family := m.powerset.filter (Clique G)
    have empty : ∅ ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),emptyClique⟩
    obtain ⟨D,hD,maxD⟩ := exists_max_image family f ⟨_,empty⟩
    have dm := mem_powerset.mp (mem_filter.mp hD).1
    have cd := (mem_filter.mp hD).2
    let r := f D
    have rn : 0 ≤ r := by simpa [r,f,available,hits] using maxD _ empty
    have bound (E) (em : E ⊆ m) (ce : Clique G E) : f E ≤ r :=
      maxD E (mem_filter.mpr ⟨mem_powerset.mpr em,ce⟩)
    have inner : ∃ u, Plan G m (inside A) d (budget A m c r) u := by
      rcases kind with lt|thin
      · apply ih m lt _ _ _ (inside_uniform (h.sub ms)) (fun v hv => hd v (ms hv)) _
          (inside_cut bound)
        intro j
        cases j <;> simp [budget,localCap,rn]
        split <;> simp [hc]
      exact thinPlan hc thin bound
    have so := outer_sub ms hp
    have lt : outer s m p ⊂ s := by
      refine ⟨so,fun sub => ?_⟩
      exact mc.not_ge (card_le_one.mpr fun x hx y hy => by
        have xp : x = p := Classical.byContradiction fun e => off (sub (ms hx)) e hx
        have yp : y = p := Classical.byContradiction fun e => off (sub (ms hy)) e hy
        exact xp.trans yp.symm)
    have nn (v) (hv : v ∈ outer s m p) : 0 ≤ replaceAt d p r v := by
      unfold replaceAt; split; exact rn; exact hd v (so hv)
    obtain ⟨t,ext⟩ := ih _ lt _ _ _ (outer_uniform ms hp bl.1 h) nn hc
      (outer_cut ms hp bl hc cut dm cd rfl)
    obtain ⟨u,hu⟩ := inner
    exact glue ms hp bl hc hu ext

/-- Lemma 2.1 on any induced vertex set. -/
theorem allocation [Fintype J] (s : Finset V) (A : V → J → Prop)
    (d : V → ℝ) (c : J → ℝ)
    (modules : ∀ j a, a ∈ s → A a j → ModuleOn G s (part G (s.filter fun v => A v j) a))
    (hd : ∀ v ∈ s, 0 ≤ d v) (hc : ∀ j, 0 ≤ c j) (cut : Cut G s A d c) :
    ∃ x : V → J → ℝ, (∀ v ∈ s, ∀ j, 0 ≤ x v j) ∧ (∀ v ∈ s, ∀ j, ¬ A v j → x v j = 0) ∧
      (∀ v ∈ s, ∑ j, x v j = d v) ∧
      (∀ C ⊆ s, Clique G C → ∀ j, ∑ v ∈ C, x v j ≤ c j) := by
  obtain ⟨_,p⟩ := plan_exists s A d c (components_iff.mpr modules) hd hc cut
  obtain ⟨y,py,eq⟩ := exactPlan hd p
  exact ⟨y,py.nn,py.supp,eq,py.cols⟩
end PFive
