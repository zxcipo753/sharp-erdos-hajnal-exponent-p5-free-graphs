module

public import PFive.Paint
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s m C : Finset V} {A : V → J → Prop}

def peak (s : Finset V) (P : Finset V → Prop) (b : V → ℝ) :=
  (insert 0 ((s.powerset.filter P).image fun C => ∑ v ∈ C, b v)).max'
    (insert_nonempty _ _)

theorem peak_max {P : Finset V → Prop} (empty : P ∅) (s : Finset V) (b : V → ℝ) :
    (∃ Q ⊆ s, P Q ∧ ∑ v ∈ Q, b v = peak s P b) ∧
    ∀ C ⊆ s, P C → ∑ v ∈ C, b v ≤ peak s P b := by
  constructor
  · have h := max'_mem (insert 0 ((s.powerset.filter P).image fun C => ∑ v ∈ C, b v))
      (insert_nonempty _ _)
    rcases mem_insert.mp h with e|e
    · exact ⟨∅,empty_subset _,empty,by rw [sum_empty]; exact e.symm⟩
    obtain ⟨Q,hq,eq⟩ := mem_image.mp e
    exact ⟨Q,mem_powerset.mp (mem_filter.mp hq).1,(mem_filter.mp hq).2,eq⟩
  intro C cs pc
  unfold peak
  apply le_max'
  exact mem_insert_of_mem (mem_image.mpr ⟨C,mem_filter.mpr ⟨mem_powerset.mpr cs,pc⟩,rfl⟩)

theorem replacement {Q : Finset V} {b : V → ℝ} (qs : Q ⊆ s) (cq : Clique G Q)
    (mx : ∀ C ⊆ s, Clique G C → ∑ v ∈ C, b v ≤ ∑ v ∈ Q, b v) :
    Cut G s (fun v (j : Q) => ¬ G.Adj j v) b (fun j => b j) := by
  intro C cs cc
  let P (i : V) := ∃ v ∈ C, ¬ G.Adj i v
  let U := Q.filter P
  have cross (x) (hx : x ∈ C) (y) (hy : y ∈ Q \ U) : G.Adj x y := by
    by_contra e
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,
      x,hx,fun ex => e ex.symm⟩)
  have dis : Disjoint C (Q \ U) := disjoint_left.mpr fun x hx hy => (cross x hx x hy).ne rfl
  have sum := mx (C ∪ (Q \ U)) (union_subset cs (sdiff_subset.trans qs))
    (joinClique cc (cq.sub sdiff_subset) cross)
  rw [sum_union dis] at sum
  have eq : available (fun v (j : Q) => ¬ G.Adj j v) (fun j => b j) C = ∑ i ∈ U, b i := by
    unfold available U
    rw [sum_filter, ← sum_coe_sort Q]
    exact sum_congr rfl fun i _ => by unfold hits; split_ifs <;> grind
  rw [eq]
  linarith [sum_sdiff (f := b) (show U ⊆ Q from filter_subset _ _)]

variable [Fintype V]

theorem paint (free : Free G) (s : Finset V) (b : V → ℝ) (W : ℝ)
    (hb : ∀ v ∈ s, 0 ≤ b v) (upper : ∀ C ⊆ s, Clique G C → ∑ v ∈ C, b v ≤ W) :
    Can G s (fun v => b v ^ 2) (W ^ 2) := by
  induction s using Finset.strongInductionOn generalizing b W with
  | _ s ih =>
    obtain ⟨⟨D,ds,cd,de⟩,best⟩ := peak_max (emptyClique (G := G)) s b
    let Q := D.filter fun v => 0 < b v
    have qd : Q ⊆ D := filter_subset _ _
    have qs := qd.trans ds
    have cq := cd.sub qd
    have eq : ∑ v ∈ Q, b v = peak s (Clique G) b := by
      rw [← de]
      exact sum_filter_of_ne fun v hv ne => (hb v (ds hv)).lt_of_ne (Ne.symm ne)
    have mx (C) (cs : C ⊆ s) (cc : Clique G C) : ∑ v ∈ C, b v ≤ ∑ v ∈ Q, b v :=
      (best C cs cc).trans_eq eq.symm
    by_cases iso : ∃ v ∈ s, ∀ w ∈ s, ¬ G.Adj v w
    · obtain ⟨a,ha,isol⟩ := iso
      have le : b a ≤ W := by simpa using upper _ (singleton_subset_iff.mpr ha) (singleClique a)
      exact Can.isolate isol (ih _ (erase_ssubset ha) b W
        (fun v hv => hb _ (mem_erase.mp hv).2)
        (fun C cs => upper C (cs.trans (erase_subset _ _)))) (by nlinarith [hb a ha])
    let B (i : Q) := row G s i
    let w (i : Q) := b i
    let R (v : V) := univ.filter (fun j : Q => ¬ G.Adj j v)
    let total (v : V) := ∑ j ∈ R v, w j
    let W' := ∑ i : Q, w i
    have wq : W' = ∑ i ∈ Q, b i := sum_coe_sort Q b
    have pos (i : Q) : 0 < w i := (mem_filter.mp i.property).2
    have bs (i : Q) : B i ⊂ s := by
      refine ⟨filter_subset _ _,fun sub => iso ⟨i,qs i.property,fun v hv => ?_⟩⟩
      exact (mem_filter.mp (sub hv)).2
    have cut := replacement qs cq mx
    have bt (v) (hv : v ∈ s) : b v ≤ total v := by
      have l := cut _ (singleton_subset_iff.mpr hv) (singleClique v)
      simpa [available,hits,total,R,w,sum_filter] using l
    have rowCan (i : Q) : Can G (B i) (fun v => b v ^ 2 / total v) W' := by
      obtain ⟨x,nn,sp,rows,cols⟩ := allocation (B i) (fun v (j : Q) => ¬ G.Adj j v)
        b w (components_iff.mp (row_uniform free cq i.property s))
        (fun v hv => hb v ((bs i).1 hv)) (fun j => (pos j).le)
        (fun C cs => cut C (cs.trans (bs i).1))
      apply Can.combine (fun _ : Q => B i) (fun j v => x v j ^ 2)
        (fun j => (w j)⁻¹) (fun j => w j ^ 2) (fun _ => Subset.refl _)
        (fun j => inv_nonneg.mpr (pos j).le)
      · intro j
        exact ih _ (bs i) (fun v => x v j) (w j) (fun v hv => nn v hv j)
          (fun C cs cc => cols C cs cc j)
      · refine sum_congr rfl fun j _ => ?_
        have := pos j
        field_simp
      intro v hv
      have er : ∑ j ∈ R v, x v j = b v :=
        (sum_filter_of_ne fun j _ ne => Classical.byContradiction
          fun e => ne (sp v hv j e)).trans (rows v hv)
      have cs := sq_sum_div_le_sum_sq_div (R v) (x v) (g := w) fun j _ => pos j
      rw [er] at cs
      refine cs.trans ?_
      simp only [hv,ite_true,div_eq_mul_inv,mul_comm (x v _ ^ 2)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
        mul_nonneg (inv_nonneg.mpr (pos j).le) (sq_nonneg _)
    have le : W' ≤ W := wq.trans_le (upper Q qs cq)
    have wn : 0 ≤ W' := sum_nonneg fun i _ => (pos i).le
    apply Can.pad (t := W' ^ 2) _ (by nlinarith)
    apply Can.combine B (fun _ v => b v ^ 2 / total v) w (fun _ => W')
      (fun i => (bs i).1) (fun i => (pos i).le) rowCan
    · rw [← sum_mul, sq]
    intro v hv
    have er : ∀ i, v ∈ B i ↔ ¬ G.Adj i.val v := by intro i; simp [B,row,hv]
    simp_rw [er,← sum_filter,← sum_mul]
    change b v ^ 2 ≤ total v * (b v ^ 2 / total v)
    by_cases z : total v = 0
    · have : b v = 0 := le_antisymm ((bt v hv).trans z.le) (hb v hv)
      simp [this]
    exact (mul_div_cancel₀ _ z).ge

def omegaWeight (G : SimpleGraph V) (b : V → ℝ) := peak univ (Clique G) b
def alphaWeight (G : SimpleGraph V) (a : V → ℝ) := peak univ (Stable G) a

/-- Theorem 1.1, with the coloring and weighted consequence together. -/
theorem coloring (free : Free G) (b : V → ℝ) (hb : ∀ v, 0 ≤ b v) :
    (∃ l, Coloring G univ l ∧ (∀ v, b v ^ 2 ≤ cover l v) ∧
      (∑ I, l I) ≤ omegaWeight G b ^ 2) ∧
    ∀ a : V → ℝ, (∀ v, 0 ≤ a v) →
      ∑ v, a v * b v ^ 2 ≤ alphaWeight G a * omegaWeight G b ^ 2 := by
  obtain ⟨l,hl,cost,cov⟩ := paint free univ b (omegaWeight G b)
    (fun v _ => hb v) (peak_max emptyClique univ b).2
  refine ⟨⟨l,hl,fun v => cov v (mem_univ v),cost.le⟩,?_⟩
  intro a ha
  rw [← cost]
  exact weighted_sum hl a ha _ (fun I st =>
    (peak_max (P := Stable G) (by simp [Stable]) univ a).2 I (subset_univ I) st)
    (fun v => cov v (mem_univ v))
end PFive
