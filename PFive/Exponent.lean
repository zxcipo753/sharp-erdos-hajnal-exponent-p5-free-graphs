module

public import PFive.Examples

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PFive
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Choose a square index so the elementary inequality log n ≤ n - 1
absorbs the logarithmic factor and any fixed additive constant. -/
theorem large_index (ε M : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, 12 ≤ k ∧ log (512 * (k:ℝ)) + M < ε * (k * log 2) := by
  have pl : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 512 (max M (4 / (ε * log 2))))
  obtain ⟨n1,hm,h⟩ := (show (512 : ℝ) < n ∧ M < n ∧ 4 / (ε * log 2) < n by
    simpa [max_lt_iff] using hn)
  have np : 0 < (n : ℝ) := by linarith
  have u := (div_lt_iff₀ (mul_pos he pl)).mp h
  refine ⟨n^2,?_,?_⟩
  · exact_mod_cast (show (12:ℝ) ≤ (n:ℝ)^2 by nlinarith)
  push_cast
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos np,log_le_sub_one_of_pos (show (0:ℝ) < 512 by norm_num),
    mul_lt_mul_of_pos_left u np]

def ratios (complement : Bool) : Set ℝ :=
  {x | ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
    2 ≤ Fintype.card V ∧ Free (if complement then Gᶜ else G) ∧
    x = log (hom G) / log (Fintype.card V)}

def exponent (complement : Bool) : ℝ := sInf (ratios complement)

theorem complement_ratios : ratios true = ratios false := by
  ext x
  constructor <;> rintro ⟨W,inst,H,n,h,rfl⟩ <;> refine ⟨W,inst,Hᶜ,n,?_,?_⟩ <;>
    simp_all only [ite_true, Bool.false_eq_true, ite_false, compl_compl, hom_compl]

theorem ratio_lower (x : ℝ) (hx : x ∈ ratios false) : 1/3 ≤ x := by
  obtain ⟨W,inst,H,hn,h,rfl⟩ := hx
  have hv : (1:ℝ) < Fintype.card W := by exact_mod_cast (show 1 < Fintype.card W from hn)
  obtain ⟨a,o⟩ := positive H (by omega)
  have ap : 0 ≤ alpha H := by linarith
  have op : 0 ≤ omega H := by linarith
  have al : alpha H ≤ hom H := le_max_left _ _
  have ol : omega H ≤ hom H := le_max_right _ _
  have cb : (Fintype.card W:ℝ) ≤ hom H ^ 3 := by
    have fr : Free H := by simpa using h
    refine (unit_bound fr).trans ?_
    rw [show hom H ^ 3 = hom H * hom H ^ 2 by ring]
    gcongr
    linarith
  have l := log_le_log (by linarith) cb
  rw [log_pow] at l
  rw [le_div_iff₀ (log_pos hv)]
  norm_num at l
  linarith

theorem near (ε : ℝ) (he : 0 < ε) : ∃ x ∈ ratios false, x < 1/3 + ε := by
  obtain ⟨k,hk,est⟩ := large_index ε 0 he
  obtain ⟨W,inst,H,fr,size,b⟩ := examples k hk
  have kp : 12 ≤ (k : ℝ) := by exact_mod_cast hk
  have kz : 0 < (k : ℝ) := by linarith
  have lo : (1:ℝ) ≤ 2 ^ (3*k) := one_le_pow₀ (by norm_num)
  have card : (Fintype.card W : ℝ) = 256*k*2^(3*k) := by exact_mod_cast size
  have v : (1:ℝ) < Fintype.card W := by rw [card]; nlinarith
  have nv : 2 ≤ Fintype.card W := by exact_mod_cast (show (1:ℝ) < Fintype.card W from v)
  have hp : 0 < hom H := lt_of_lt_of_le (by linarith [(positive H (by omega)).1] : 0 < alpha H)
    (le_max_left _ _)
  refine ⟨_,⟨W,inst,H,nv,by simpa using fr,rfl⟩,?_⟩
  rw [div_lt_iff₀ (log_pos v)]
  refine lt_of_le_of_lt (log_le_log hp b) ?_
  rw [card,log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity : (256:ℝ)*k ≠ 0) (by positivity),log_pow]
  push_cast
  have lp := log_nonneg (show (1:ℝ) ≤ 256 * k by linarith)
  have l2 := log_pos (show (1:ℝ) < 2 by norm_num)
  linarith [mul_nonneg he.le lp,mul_pos he (mul_pos kz l2)]

theorem sharp_exponent : exponent false = 1/3 ∧ exponent true = 1/3 := by
  unfold exponent
  rw [complement_ratios,and_self]
  obtain ⟨y,hy,_⟩ := near 1 (by norm_num)
  refine le_antisymm (le_of_forall_pos_lt_add fun ε he => ?_) (le_csInf ⟨y,hy⟩ ratio_lower)
  obtain ⟨z,hz,l⟩ := near ε he
  exact lt_of_le_of_lt (csInf_le ⟨1/3,ratio_lower⟩ hz) l
end PFive
