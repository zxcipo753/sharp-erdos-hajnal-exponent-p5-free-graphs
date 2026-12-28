module

public import PFive.Exponent

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PFive
variable {V : Type} [Fintype V] {G : SimpleGraph V}

def costs (G : SimpleGraph V) :=
  {t : ℝ | Can G univ (fun _ => 1) t}

def chiF (G : SimpleGraph V) := sInf (costs G)

theorem min_cost (h : Free G) :
    chiF G ∈ costs G ∧ chiF G ≤ omega G ^ 2 := by
  obtain ⟨l,hl,cv,cl⟩ := (coloring h (fun _ => 1) (by simp)).1
  simp only [one_pow] at cv
  let W := omega G ^ 2
  let K : Set (Finset V → ℝ) := Set.Icc 0 (fun _ => W) ∩
    {f | (∀ I, ¬ Stable G I → f I = 0) ∧ ∀ v, 1 ≤ cover f v}
  have cont (v : V) : Continuous (fun f : Finset V → ℝ => cover f v) := by
    simp only [cover,← sum_filter]
    fun_prop
  have compact : IsCompact K := by
    apply isCompact_Icc.inter_right
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact IsClosed.inter
      (isClosed_iInter fun I => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply I) continuous_const)
      (isClosed_iInter fun v => isClosed_le continuous_const (cont v))
  have mem (f) (hf : Coloring G univ f) (cf : ∀ v, 1 ≤ cover f v)
      (le : ∑ I, f I ≤ W) : f ∈ K := by
    refine ⟨⟨hf.nn,fun I => (single_le_sum (fun J _ => hf.nn J) (mem_univ I)).trans le⟩,
      fun I bad => Classical.byContradiction (fun ne => bad (hf.valid I ne).2),cf⟩
  have lk := mem l hl cv cl
  obtain ⟨f,hf,minf⟩ := compact.exists_isMinOn ⟨l,lk⟩
    (show Continuous (fun f : Finset V → ℝ => ∑ I, f I) by fun_prop).continuousOn
  have good : (∑ I, f I) ∈ costs G := by
    refine ⟨f,⟨hf.1.1,fun I hi => ⟨subset_univ _,?_⟩⟩,rfl,fun v _ => hf.2.2 v⟩
    exact Classical.byContradiction fun bad => hi (hf.2.1 I bad)
  have bound : ∑ I, f I ≤ W := le_trans (minf lk) cl
  have least : IsLeast (costs G) (∑ I, f I) := by
    refine ⟨good,?_⟩
    rintro t ⟨g,hg,rfl,cg⟩
    rcases le_total (∑ I, g I) W with l'|l'
    · exact minf (mem g hg (fun v => cg v (mem_univ _)) l')
    exact bound.trans l'
  unfold chiF
  rw [least.csInf_eq]
  exact ⟨good,bound⟩

theorem fraction_lower (h : Free G) : (Fintype.card V : ℝ) ≤ alpha G * chiF G := by
  obtain ⟨l,hl,cost,cov⟩ := (min_cost h).1
  have u := weighted_sum (b := fun _ => 1) hl (fun _ => 1) (by simp) (alpha G)
    (fun I st => (peak_max (P := Stable G) (by simp [Stable]) univ (fun _ => 1)).2
      I (subset_univ _) st) (fun v => cov v (mem_univ _))
  simpa [cost] using u

theorem unbounded (d : ℝ) (hd : 0 ≤ d) (hd' : d < 2) (B : ℝ) :
    ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
      1 ≤ Fintype.card V ∧ Free G ∧
      B < (Fintype.card V:ℝ) / (alpha G * omega G ^ d) ∧
      B < chiF G / omega G ^ d := by
  let M := max B 1
  have mp : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨k,hk,est⟩ := large_index ((2-d)/2) ((log M + log 2)/2) (by linarith)
  obtain ⟨G,h,ss,cs⟩ := small_graph k hk
  let W := Fin ((2^k)^2)
  have kp : 12 ≤ (k:ℝ) := by exact_mod_cast hk
  have kz : 0 < (k:ℝ) := by linarith
  have size : (Fintype.card W : ℝ) = ((2:ℝ)^k)^2 := by simp [W]
  have nv : 1 ≤ Fintype.card W := by rw [show Fintype.card W = (2 ^ k)^2 from Fintype.card_fin _]; exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨a,o⟩ := positive G nv
  have ap : 0 < alpha G := by linarith
  have op : 0 < omega G := by linarith
  have dp := Real.rpow_pos_of_pos op d
  obtain ⟨I,hi,ei⟩ := (unit_max (Stable G) (by simp [Stable])).1
  obtain ⟨C,hc,ec⟩ := (unit_max (Clique G) emptyClique).1
  have au : alpha G ≤ 2 := by
    unfold alpha alphaWeight; rw [← ei]; exact_mod_cast ss I hi
  have ou : omega G ≤ 512 * k * 2^k := by
    unfold omega omegaWeight; rw [← ec]
    have l : (C.card : ℝ) < 256 * k * 2^k := by exact_mod_cast cs C hc
    linarith [Nat.cast_nonneg (α := ℝ) C.card]
  have main : M * (alpha G * omega G ^ d) < Fintype.card W := by
    rw [size,← log_lt_log_iff (by positivity) (by positivity),log_mul mp.ne'
      (mul_pos ap dp).ne',log_mul ap.ne' dp.ne',log_rpow op,log_pow,log_pow]
    have u := log_le_log op ou
    rw [log_mul (by positivity) (by positivity),log_pow] at u
    have lp := log_nonneg (show (1:ℝ) ≤ 512 * k by linarith)
    push_cast
    linarith [log_le_log ap au,mul_le_mul_of_nonneg_left u hd,
      mul_le_mul_of_nonneg_right hd'.le lp]
  have smaller := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (show B ≤ M from le_max_left _ _) (mul_pos ap dp).le) main
  refine ⟨W,inferInstance,G,nv,h,(lt_div_iff₀ (mul_pos ap dp)).mpr smaller,?_⟩
  apply (lt_div_iff₀ dp).mpr
  apply lt_of_mul_lt_mul_left _ ap.le
  rw [show alpha G * (B * omega G ^ d) = B * (alpha G * omega G ^ d) by ring]
  exact smaller.trans_le (fraction_lower h)

/-- Theorem 1.2. The flag distinguishes the path from its complement.
The same witness works for both off-diagonal ratios. -/
theorem sharp :
    (exponent false = 1/3 ∧ exponent true = 1/3) ∧
    (∀ k : ℕ, 12 ≤ k → ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
      Free G ∧ Fintype.card V = 256*k*2^(3*k) ∧ hom G ≤ (512:ℝ)*k*2^k) ∧
    (∀ d : ℝ, 0 ≤ d → d < 2 → ∀ B : ℝ,
      ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
        1 ≤ Fintype.card V ∧ Free G ∧
        B < (Fintype.card V:ℝ) / (alpha G * omega G ^ d) ∧
        B < chiF G / omega G ^ d) :=
  ⟨sharp_exponent,examples,unbounded⟩
end PFive
