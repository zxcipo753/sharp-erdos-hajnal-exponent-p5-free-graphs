module

public import PFive.Blocks

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s m C : Finset V} {A : V → J → Prop}

variable [Fintype J] {d : V → ℝ} {c : J → ℝ} {x : V → J → ℝ}

def available (A : V → J → Prop) (c : J → ℝ) (C : Finset V) :=
  ∑ j, if hits A C j then c j else 0

def Cut (G : SimpleGraph V) (s : Finset V) (A : V → J → Prop)
    (d : V → ℝ) (c : J → ℝ) :=
  ∀ C ⊆ s, Clique G C → ∑ v ∈ C, d v ≤ available A c C

structure Plan (G : SimpleGraph V) (s : Finset V) (A : V → J → Prop)
    (d : V → ℝ) (c : J → ℝ) (x : V → J → ℝ) : Prop where
  nn : ∀ v ∈ s, ∀ j, 0 ≤ x v j
  supp : ∀ v ∈ s, ∀ j, ¬ A v j → x v j = 0
  rows : ∀ v ∈ s, d v ≤ ∑ j, x v j
  cols : ∀ C ⊆ s, Clique G C → ∀ j, ∑ v ∈ C, x v j ≤ c j

theorem completePlan [Fintype V] (cs : Clique G s) (hd : ∀ v ∈ s, 0 ≤ d v)
    (hc : ∀ j, 0 ≤ c j) (cut : Cut G s A d c) : ∃ x, Plan G s A d c x := by
  have hall (C : Finset V) :
      ∑ v ∈ C, (if v ∈ s then d v else 0) ≤ ∑ j with hits A C j, c j := by
    rw [← sum_filter]
    let D := C.filter (· ∈ s)
    have ds : D ⊆ s := fun v hv => (mem_filter.mp hv).2
    refine (cut D ds (cs.sub ds)).trans ?_
    unfold available
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hc j)
    intro j hj
    obtain ⟨v,hv,av⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,v,(mem_filter.mp hv).1,av⟩
  obtain ⟨t,nn,sp,r,b⟩ := divisible _ c A (by intro v; split; exact hd v ‹_›; exact le_rfl) hc hall
  refine ⟨t,fun v _ => nn v, fun v _ => sp v, ?_, ?_⟩
  · intro v hv; exact le_of_eq (by simpa [hv] using (r v).symm)
  · intro C _ _ j
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => nn v j).trans (b j)

def localCap (A : V → J → Prop) (m : Finset V) (c : J → ℝ) (j : J) :=
  if Covers A m j then 0 else c j

def inside (A : V → J → Prop) (v : V) (j : Option J) :=
  match j with
  | none => True
  | some k => A v k

def budget (A : V → J → Prop) (m : Finset V) (c : J → ℝ) (r : ℝ) : Option J → ℝ
  | none => r
  | some k => localCap A m c k

omit [Fintype J] in
theorem inside_uniform (h : Uniform G m A) : Uniform G m (inside A) := by
  intro j
  cases j with
  | none => simp [inside]
  | some k => exact h k

theorem inside_cut {r : ℝ}
    (bound : ∀ D ⊆ m, Clique G D → (∑ v ∈ D, d v) - available A (localCap A m c) D ≤ r) :
    Cut G m (inside A) d (budget A m c r) := by
  intro D ds cd
  unfold available
  rw [Fintype.sum_option]
  have eq (j : J) : hits (inside A) D (some j) = hits A D j := rfl
  by_cases ne : D.Nonempty
  · have hh : hits (inside A) D none := ⟨ne.choose,ne.choose_spec,trivial⟩
    simp only [hh, ite_true, eq, budget]
    exact sub_le_iff_le_add.mp (bound D ds cd)
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp [hits]

/-- When no local support contains an edge, spend its full amount
at each eligible vertex. The extra column pays positive deficits. -/
theorem thinPlan (hc : ∀ j, 0 ≤ c j)
    (thin : ∀ j x, x ∈ m → A x j → ∀ y, y ∈ m → A y j → G.Adj x y → Covers A m j)
    {r : ℝ} (bound : ∀ D ⊆ m, Clique G D →
      (∑ v ∈ D, d v) - available A (localCap A m c) D ≤ r) :
    ∃ x, Plan G m (inside A) d (budget A m c r) x := by
  let b := localCap A m c
  let t (v : V) (j : J) := if A v j then b j else 0
  let u (v : V) := d v - ∑ j, t v j
  let x (v : V) (j : Option J) := Option.elim j (max (u v) 0) (t v)
  have bn (j) : 0 ≤ b j := by unfold b localCap; split <;> simp [hc]
  have tn (v j) : 0 ≤ t v j := by unfold t; split <;> simp [bn]
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro v _ j
    cases j
    · exact le_max_right _ _
    · exact tn v _
  · intro v _ j hj
    cases j with
    | none => exact False.elim (hj trivial)
    | some k => exact ite_eq_right (show ¬ A v k from hj)
  · intro v _
    rw [Fintype.sum_option]
    exact sub_le_iff_le_add.mp (le_max_left (u v) 0)
  · intro D ds cd j
    have col (E : Finset V) (es : E ⊆ D) (k : J) :
        ∑ v ∈ E, t v k = if hits A E k then b k else 0 := by
      by_cases h : hits A E k
      · rw [ite_eq_left h]
        obtain ⟨a,ha,aa⟩ := h
        rw [sum_eq_single_of_mem a ha]
        · exact ite_eq_left aa
        · intro v hv ne
          by_cases av : A v k
          · have cov := thin k v (ds (es hv)) av a (ds (es ha)) aa
              (cd v (es hv) a (es ha) ne)
            simp [t,b,localCap,cov]
          exact ite_eq_right av
      rw [ite_eq_right h]
      exact sum_eq_zero fun v hv => ite_eq_right (fun av => h ⟨v,hv,av⟩)
    cases j with
    | some k =>
      change ∑ v ∈ D, t v k ≤ b k
      rw [col D (Subset.refl D) k]
      split <;> simp [bn]
    | none =>
      let E := D.filter (fun v => 0 < u v)
      have es : E ⊆ D := filter_subset _ _
      have eq : ∑ v ∈ D, x v none = ∑ v ∈ E, u v := by
        unfold E
        rw [sum_filter]
        refine sum_congr rfl fun v _ => ?_
        change max (u v) 0 = _
        split <;> grind
      rw [eq]
      unfold u
      rw [sum_sub_distrib,sum_comm]
      simp_rw [col E es]
      exact bound E (es.trans ds) (cd.sub es)

theorem exactPlan (hd : ∀ v ∈ s, 0 ≤ d v) (p : Plan G s A d c x) :
    ∃ y, Plan G s A d c y ∧ ∀ v ∈ s, ∑ j, y v j = d v := by
  let f (v : V) := d v / ∑ j, x v j
  let y (v : V) (j : J) := f v * x v j
  have nn (v) (hv : v ∈ s) : 0 ≤ f v :=
    div_nonneg (hd v hv) ((hd v hv).trans (p.rows v hv))
  have eq (v) (hv : v ∈ s) : ∑ j, y v j = d v := by
    unfold y f
    rw [← mul_sum]
    rcases (show 0 ≤ ∑ j, x v j from (hd v hv).trans (p.rows v hv)).eq_or_lt with e|e
    · have z := le_antisymm ((p.rows v hv).trans e.ge) (hd v hv)
      simp [z]
    exact div_mul_cancel₀ _ e.ne'
  refine ⟨y,⟨fun v hv j => mul_nonneg (nn v hv) (p.nn v hv j),
    fun v hv j hj => by simp [y,p.supp v hv j hj],fun v hv => (eq v hv).ge,?_⟩,eq⟩
  intro D ds cd j
  refine le_trans (sum_le_sum fun v hv => ?_) (p.cols D ds cd j)
  apply mul_le_of_le_one_left (p.nn v (ds hv) j)
  exact div_le_one_of_le₀ (p.rows v (ds hv)) ((hd v (ds hv)).trans (p.rows v (ds hv)))
end PFive
