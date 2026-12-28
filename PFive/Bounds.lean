module

public import PFive.Local
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PFive.Random

theorem product_bound {I : Type} (x : I → ℝ) (D : Finset I)
    (hx : ∀ i ∈ D, 0 ≤ x i ∧ x i ≤ 1/2) :
    exp (-2 * ∑ i ∈ D, x i) ≤ ∏ i ∈ D, (1 - x i) := by
  rw [mul_sum,exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => (exp_pos _).le)
  intro i hi
  obtain ⟨l,u⟩ := hx i hi
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (2 * x i))
    (show 0 ≤ 1 - x i by linarith)]

theorem rare (k r : ℕ) (kr : 12 ≤ (k : ℝ) * r) :
    (↑(((2 ^ k)^2 : ℕ).choose r) : ℝ) * exp (-4 * k * r) ≤ 1/16 := by
  have e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  calc
    _ ≤ (((2 : ℝ)^k)^2)^r * exp (-4 * k * r) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact_mod_cast Nat.choose_le_pow ((2 ^ k)^2) r
    _ ≤ ((exp 1 ^ k)^2)^r * exp (-4 * k * r) := by gcongr
    _ = exp (2 * k * r) * exp (-4 * k * r) := by
      rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul]
      push_cast
      ring_nf
    _ = (exp (2 * k * r))⁻¹ := by rw [← exp_add,← exp_neg]; congr 1; ring
    _ ≤ _ := by
      rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [add_one_le_exp (2 * k * r)]

theorem parameters (k m r : ℕ) (hk : 12 ≤ k) (hm : 1 ≤ m) (hr : r = 256 * k * m)
    (p : ℝ) (hp : p = 1 / (10 * m)) :
    12 ≤ (k : ℝ) * r ∧ 3 < r ∧ 0 < p ∧ p ≤ 1 ∧ 2 * p^3 ≤ 1/2 ∧
    (3 * (m : ℝ)^2 * (2 * p^3) + 1/16 ≤ 1/4) ∧
    ((r.choose 2 : ℝ) * (m : ℝ)^2 * (2 * p^3) + 1/16 ≤ k * (r : ℝ)) ∧
    ((1-p) ^ (r.choose 2) ≤ exp (-6 * k * r)) := by
  have km : 12 ≤ (k : ℝ) := by exact_mod_cast hk
  have mm : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have rm : (r : ℝ) = 256 * k * m := by exact_mod_cast hr
  have mp : 0 < (m : ℝ) := by linarith
  have rl : 4 ≤ (r : ℝ) := by nlinarith
  have kr : 12 ≤ (k : ℝ) * r := by nlinarith
  have pp : 0 < p := by rw [hp]; positivity
  have pu : p ≤ 1/10 := by rw [hp]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have small : p^3 ≤ (1/10 : ℝ)^3 := by gcongr
  have e : (m : ℝ)^2 * (2 * p^3) = 2 / (1000 * m) := by rw [hp]; field_simp; ring
  refine ⟨kr,by exact_mod_cast (show (3:ℝ) < r by linarith),pp,by linarith,
    by norm_num at small; linarith,?_,?_,?_⟩
  · rw [mul_assoc (3:ℝ),e]
    have h : (2:ℝ) / (1000 * m) ≤ 2/1000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  · rw [mul_assoc,e,Nat.cast_choose_two]
    have eq : (r : ℝ)^2 * (2 / (1000 * m)) = 512/1000 * k * r := by
      rw [rm]; field_simp; ring
    have h : (r : ℝ) * (r - 1) / 2 ≤ (r : ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 2 / (1000 * m) by positivity)]
  calc
    _ ≤ exp (-p) ^ (r.choose 2) := by
      have l : 1 - p ≤ exp (-p) := by linarith [add_one_le_exp (-p)]
      exact pow_le_pow_left₀ (by linarith) l _
    _ ≤ _ := by
      rw [← exp_nat_mul,exp_le_exp,Nat.cast_choose_two,hp]
      field_simp
      nlinarith [congrArg (fun z : ℝ => z * (r : ℝ)) rm]

end PFive.Random
