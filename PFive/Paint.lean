module

public import PFive.Allocation
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s m C : Finset V} {A : V → J → Prop}

variable [Fintype V]

def cover (l : Finset V → ℝ) (v : V) := ∑ I, if v ∈ I then l I else 0

structure Coloring (G : SimpleGraph V) (s : Finset V) (l : Finset V → ℝ) : Prop where
  nn : ∀ I, 0 ≤ l I
  valid : ∀ I, l I ≠ 0 → I ⊆ s ∧ Stable G I

def Can (G : SimpleGraph V) (s : Finset V) (b : V → ℝ) (t : ℝ) :=
  ∃ l, Coloring G s l ∧ (∑ I, l I) = t ∧ ∀ v ∈ s, b v ≤ cover l v

variable {b : V → ℝ} {t : ℝ}

theorem Can.pad (h : Can G s b t) {u : ℝ} (le : t ≤ u) : Can G s b u := by
  obtain ⟨l,hl,cost,cov⟩ := h
  let f (I : Finset V) := if I = ∅ then u - t else 0
  refine ⟨fun I => l I + f I,⟨fun I => add_nonneg (hl.nn I)
    (by unfold f; split <;> linarith),?_⟩,?_,?_⟩
  · intro I hi
    by_cases e : I = ∅
    · simp [e,Stable]
    exact hl.valid I (by simpa [f,e] using hi)
  · rw [sum_add_distrib,cost]
    simp [f]
  · intro v hv
    refine (cov v hv).trans (sum_le_sum fun I _ => ?_)
    split
    · exact le_add_of_nonneg_right (by unfold f; split <;> linarith)
    exact le_rfl

theorem Can.isolate {a : V} (iso : ∀ v ∈ s, ¬ G.Adj a v)
    (h : Can G (s.erase a) b t) (ba : b a ≤ t) : Can G s b t := by
  obtain ⟨l,hl,cost,cov⟩ := h
  by_cases ha : a ∈ s
  case neg =>
    rw [erase_eq_of_notMem ha] at hl cov
    exact ⟨l,hl,cost,cov⟩
  let f (I J : Finset V) := if insert a I = J then l I else 0
  have nn (I J) : 0 ≤ f I J := by unfold f; split; exact hl.nn I; exact le_rfl
  refine ⟨fun J => ∑ I, f I J,⟨fun J => sum_nonneg fun I _ => nn I J,?_⟩,?_,?_⟩
  · intro J hj
    obtain ⟨I,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hj
    unfold f at hi
    split at hi
    case isFalse => contradiction
    subst J
    obtain ⟨sub,st⟩ := hl.valid I hi
    have subS := sub.trans (erase_subset _ _)
    refine ⟨insert_subset ha subS,?_⟩
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|u <;> rcases mem_insert.mp hy with rfl|v
    · exact iso _ ha
    · exact iso _ (subS v)
    · exact fun e => iso _ (subS u) e.symm
    · exact st _ u _ v
  · rw [sum_comm]; simpa [f] using cost
  · intro v hv
    have eq : cover (fun J => ∑ I, f I J) v =
        ∑ I, if v ∈ insert a I then l I else 0 := by
      unfold cover
      simp_rw [← sum_filter]
      rw [sum_comm]
      simp [f,sum_filter]
    rw [eq]
    by_cases e : v = a
    · subst v; simpa [cost] using ba
    simpa [cover,e] using cov v (mem_erase.mpr ⟨e,hv⟩)

theorem Can.combine {K : Type} [Fintype K] (m : K → Finset V) (d : K → V → ℝ)
    (w r : K → ℝ) (sub : ∀ k, m k ⊆ s) (hw : ∀ k, 0 ≤ w k)
    (plans : ∀ k, Can G (m k) (d k) (r k))
    (cost : ∑ k, w k * r k = t)
    (enough : ∀ v ∈ s, b v ≤ ∑ k, if v ∈ m k then w k * d k v else 0) :
    Can G s b t := by
  unfold Can at plans
  choose l hl cl cv using plans
  refine ⟨fun I => ∑ k, w k * l k I,⟨fun I => sum_nonneg fun k _ =>
    mul_nonneg (hw k) ((hl k).nn I),?_⟩,?_,?_⟩
  · intro I h
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨u,v⟩ := (hl k).valid I (right_ne_zero_of_mul hk)
    exact ⟨u.trans (sub k),v⟩
  · rw [sum_comm]; simp_rw [← mul_sum,cl]; exact cost
  · intro v hv
    unfold cover
    rw [← sum_filter,sum_comm]
    refine (enough v hv).trans (sum_le_sum fun k _ => ?_)
    rw [← mul_sum,sum_filter]
    split
    · exact mul_le_mul_of_nonneg_left (cv k v ‹_›) (hw k)
    exact mul_nonneg (hw k) (sum_nonneg fun I _ => by split; exact (hl k).nn I; exact le_rfl)

theorem weighted_sum {l : Finset V → ℝ} (hl : Coloring G s l)
    (a : V → ℝ) (ha : ∀ v, 0 ≤ a v) (al : ℝ)
    (upper : ∀ I, Stable G I → ∑ v ∈ I, a v ≤ al)
    (cov : ∀ v, b v ≤ cover l v) :
    ∑ v, a v * b v ≤ al * ∑ I, l I := by
  refine (sum_le_sum (s := univ) fun v _ => mul_le_mul_of_nonneg_left (cov v) (ha v)).trans ?_
  unfold cover
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun I _ => ?_
  by_cases e : l I = 0
  · simp [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (upper I (hl.valid I e).2) (hl.nn I))
  simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,sum_mul]
  exact le_rfl
end PFive
