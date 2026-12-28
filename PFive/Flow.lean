module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace PFive

variable {V J : Type} [Fintype V] [Fintype J]

def hits (A : V → J → Prop) (S : Finset V) (j : J) : Prop :=
  ∃ i ∈ S, A i j

/-- Divisible Hall theorem. Minimize the sum of squared shortfalls.
Suppliers adjacent to the most deprived recipients must be saturated
and cannot serve anyone with strictly smaller shortfall. -/
theorem divisible (r : V → ℝ) (c : J → ℝ) (A : V → J → Prop)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ j, 0 ≤ c j)
    (hall : ∀ S, ∑ i ∈ S, r i ≤ ∑ j with hits A S j, c j) :
    ∃ t : V → J → ℝ, (∀ i j, 0 ≤ t i j) ∧ (∀ i j, ¬ A i j → t i j = 0) ∧
      (∀ i, ∑ j, t i j = r i) ∧ (∀ j, ∑ i, t i j ≤ c j) := by
  let K : Set (V → J → ℝ) := {t | (∀ i j, 0 ≤ t i j) ∧
    (∀ i j, ¬ A i j → t i j = 0) ∧ (∀ i, ∑ j, t i j ≤ r i) ∧
    ∀ j, ∑ i, t i j ≤ c j}
  have closed : IsClosed K := by
    simp only [K, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const) ?_
    exact IsClosed.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
      (isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const)
  have compact : IsCompact K := by
    apply (isCompact_Icc (a := (0 : V → J → ℝ)) (b := fun i _ => r i)).of_isClosed_subset closed
    intro t ht
    exact ⟨ht.1, fun i j => (single_le_sum (fun k _ => ht.1 i k) (mem_univ j)).trans
      (ht.2.2.1 i)⟩
  let loss (t : V → J → ℝ) := ∑ i, (r i - ∑ j, t i j)^2
  have zero : (fun _ _ => 0) ∈ K := by simp [K, hr, hc]
  obtain ⟨t, ht, opt⟩ := compact.exists_isMinOn ⟨_, zero⟩
    (show Continuous loss by unfold loss; fun_prop).continuousOn
  obtain ⟨nn, supp, rows, cols⟩ := ht
  let d (i : V) := r i - ∑ j, t i j
  have move (j : J) (u : V → ℝ) (lo : ∀ i, 0 ≤ t i j + u i)
      (su : ∀ i, ¬ A i j → u i = 0) (hi : ∀ i, u i ≤ d i)
      (cap : (∑ i, t i j) + ∑ i, u i ≤ c j) :
      0 ≤ ∑ i, ((u i)^2 - 2 * d i * u i) := by
    let y (i : V) (k : J) := t i k + if j = k then u i else 0
    have sums (i) : ∑ k, y i k = (∑ k, t i k) + u i := by simp [y, sum_add_distrib]
    have hy : y ∈ K := by
      refine ⟨fun i k => ?_, fun i k h => ?_, fun i => ?_, fun k => ?_⟩
      · by_cases h : j = k
        · subst k; simpa [y] using lo i
        · simpa [y, h] using nn i k
      · by_cases e : j = k
        · subst k; simp [y, supp i j h, su i h]
        · simp [y, supp i k h, e]
      · rw [sums]
        exact add_le_of_le_sub_left (hi i)
      · by_cases e : j = k
        · subst k; simpa [y, sum_add_distrib] using cap
        · simpa [y, e] using cols k
    have h := sub_nonneg.mpr (show loss t ≤ loss y from opt hy)
    unfold loss at h
    rw [← sum_sub_distrib] at h
    refine h.trans (sum_le_sum fun i _ => ?_)
    rw [sums]
    unfold d
    exact le_of_eq (by ring)
  refine ⟨t, nn, supp, fun v => (rows v).antisymm ?_, cols⟩
  by_contra! hv
  obtain ⟨a, _, ha⟩ := exists_max_image univ d ⟨v, mem_univ v⟩
  have da : 0 < d a := (sub_pos.mpr hv).trans_le (ha v (mem_univ v))
  let S := univ.filter fun i => d i = d a
  have mem (i) : i ∈ S ↔ d i = d a := by simp [S]
  have full (j) (hj : hits A S j) : c j ≤ ∑ i ∈ S, t i j := by
    obtain ⟨i, hi, hij⟩ := hj
    have di := (mem i).mp hi
    have tight : c j ≤ ∑ k, t k j := by
      by_contra! h
      let e := min (d i) (c j - ∑ k, t k j)
      have ep : 0 < e := lt_min (di.symm ▸ da) (sub_pos.mpr h)
      have ed : e ≤ d i := min_le_left _ _
      have H := move j (fun k => if i = k then e else 0)
        (fun k => add_nonneg (nn k j) (by split <;> linarith))
        (by intro k hk; split <;> grind)
        (by intro k; split; · exact ‹i = k› ▸ ed
            · exact sub_nonneg.mpr (rows k))
        (by rw [Fintype.sum_ite_eq]; exact add_le_of_le_sub_left (min_le_right _ _))
      rw [sum_eq_single i] at H
      · simp only [ite_true, eq_self] at H
        nlinarith
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    refine tight.trans (le_of_eq (sum_subset (subset_univ S) ?_).symm)
    intro k _ hk
    by_contra h
    have dk : d k < d i := di.symm ▸ lt_of_le_of_ne (ha k (mem_univ k)) (mt (mem k).mpr hk)
    have ik : i ≠ k := by grind
    let e := min (t k j) ((d i - d k) / 2)
    have ep : 0 < e := lt_min (lt_of_le_of_ne (nn k j) (Ne.symm h)) (by linarith)
    have ed : e ≤ (d i - d k) / 2 := min_le_right _ _
    have et : e ≤ t k j := min_le_left _ _
    let u (l : V) := (if i = l then e else 0) - if k = l then e else 0
    have H := move j u
      (by intro l; unfold u; have := nn l j; split_ifs <;> grind)
      (by intro l hl; have := supp l j hl; unfold u; split_ifs <;> grind)
      (by intro l; have dl : 0 ≤ d l := sub_nonneg.mpr (rows l)
          have dk' : 0 ≤ d k := sub_nonneg.mpr (rows k)
          unfold u; split_ifs <;> grind)
      (by simpa [u, sum_sub_distrib] using cols j)
    rw [← sum_erase_add _ _ (mem_univ i), sum_eq_single k] at H
    · simp [u, ik, Ne.symm ik] at H
      nlinarith
    · intro l hl hkl
      simp [u, Ne.symm hkl, Ne.symm (mem_erase.mp hl).1]
    · simp [ik.symm]
  have strict : ∑ i ∈ S, ∑ j, t i j < ∑ i ∈ S, r i :=
    sum_lt_sum (fun i _ => rows i) ⟨a, (mem a).mpr rfl, sub_pos.mp da⟩
  apply (not_lt_of_ge (hall S))
  refine lt_of_le_of_lt ?_ strict
  rw [sum_comm]
  exact (sum_le_sum fun j hj => full j (mem_filter.mp hj).2).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
      sum_nonneg fun i _ => nn i j)

end PFive
