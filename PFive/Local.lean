module

public import PFive.Flow

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace PFive.Random
variable {E I : Type} [Fintype E]

def wt (p : ℝ) (b : Bool) := if b then p else 1 - p
def mass (p : ℝ) (P : (E → Bool) → Prop) :=
  ∑ f : E → Bool, if P f then ∏ e, wt p (f e) else 0

def fixed (U : Finset E) (b : Bool) (f : E → Bool) := ∀ e ∈ U, f e = b

def flip (e : E) (f : E → Bool) (i : E) := if i = e then !(f i) else f i

theorem single (p : ℝ) (e : E) (b : Bool) (P : (E → Bool) → Prop)
    (inv : ∀ f, P (flip e f) ↔ P f) :
    mass p (fun f => P f ∧ f e = b) = mass p P * wt p b := by
  let σ : (E → Bool) ≃ (E → Bool) :=
    ⟨flip e,flip e,by intro f; funext i; simp [flip]; split <;> simp,
      by intro f; funext i; simp [flip]; split <;> simp⟩
  let g (f : E → Bool) := if P f ∧ f e = b then ∏ i, wt p (f i) else 0
  let h (f : E → Bool) := (if P f then ∏ i, wt p (f i) else 0) * wt p b
  have point (f : E → Bool) : g f + g (σ f) = h f + h (σ f) := by
    have un (i) (hi : i ∈ univ.erase e) : flip e f i = f i :=
      ite_eq_right (mem_erase.mp hi).1
    have eq : ∏ i ∈ univ.erase e, wt p (flip e f i) =
        ∏ i ∈ univ.erase e, wt p (f i) := prod_congr rfl fun i hi => by rw [un i hi]
    change g f + g (flip e f) = h f + h (flip e f)
    unfold g h
    rw [← prod_erase_mul _ _ (mem_univ e),← prod_erase_mul univ (fun i => wt p (flip e f i))
      (mem_univ e),eq]
    have fe : flip e f e = !(f e) := ite_eq_left rfl
    by_cases pf : P f <;> cases b <;> cases ef : f e <;>
      simp [inv,pf,fe,ef,wt] <;> ring
  have hsum := sum_congr (s₁ := univ) rfl fun f _ => point f
  rw [sum_add_distrib,sum_add_distrib,σ.sum_comp g,σ.sum_comp h] at hsum
  unfold mass
  rw [sum_mul]
  have eq : ∑ f, g f = ∑ f, h f := by linarith
  refine Eq.trans (b := ∑ f, g f) ?_ eq
  refine sum_congr rfl fun f _ => ?_
  unfold g; split_ifs <;> grind

theorem independent (p : ℝ) (U : Finset E) (b : Bool) (P : (E → Bool) → Prop)
    (inv : ∀ e ∈ U, ∀ f, P (flip e f) ↔ P f) :
    mass p (fun f => P f ∧ fixed U b f) = mass p P * wt p b ^ U.card := by
  induction U using Finset.induction_on with
  | empty => simp [fixed]
  | @insert e U ne ih =>
    have eq : (fun f => P f ∧ fixed (insert e U) b f) =
        (fun f => (P f ∧ fixed U b f) ∧ f e = b) := by
      funext f; simp [fixed]; tauto
    rw [eq,single p e b,ih (fun i hi => inv i (mem_insert_of_mem hi)),card_insert_of_notMem ne,
      pow_succ,mul_assoc]
    intro f
    simp only [inv e (mem_insert_self _ _),fixed]
    have same (i) (hi : i ∈ U) : flip e f i = f i := ite_eq_right (by grind)
    grind

def avoid (U : I → Finset E) (b : I → Bool) (S : Finset I) (f : E → Bool) :=
  ∀ i ∈ S, ¬ fixed (U i) (b i) f

theorem lll (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (F : Finset I) (U : I → Finset E) (b : I → Bool) (x : I → ℝ)
    (hx : ∀ i ∈ F, x i < 1)
    (criterion : ∀ i ∈ F, ∀ D ⊆ F, (∀ j ∈ D, ¬ Disjoint (U i) (U j)) →
      wt p (b i) ^ (U i).card ≤ x i * ∏ j ∈ D, (1 - x j)) :
    ∃ f, avoid U b F f := by
  let M (S) := mass p (avoid U b S)
  let q (i) := 1 - x i
  have qp (i) (hi : i ∈ F) : 0 < q i := sub_pos.mpr (hx i hi)
  have nn (f : E → Bool) : 0 ≤ ∏ e, wt p (f e) :=
    prod_nonneg fun e _ => by unfold wt; split <;> linarith
  have bound (S : Finset I) (sf : S ⊆ F) (T : Finset I) (ts : T ⊆ S) :
      M T * ∏ j ∈ S \ T, q j ≤ M S := by
    induction S using Finset.strongInductionOn generalizing T with
    | _ S ih =>
      by_cases st : S ⊆ T
      · simp [Subset.antisymm ts st]
      obtain ⟨i,hi,nt⟩ := not_subset.mp st
      let R := S.erase i
      let D := R.filter (fun j => ¬ Disjoint (U i) (U j))
      let H := R \ D
      have rs : R ⊂ S := erase_ssubset hi
      have rf := rs.1.trans sf
      have dr : D ⊆ R := filter_subset _ _
      have tr : T ⊆ R := subset_erase.mpr ⟨ts,nt⟩
      have hr : H ⊆ R := sdiff_subset
      have lower : M H * ∏ j ∈ D, q j ≤ M R := by
        have eq : R \ H = D := by ext; simp [H,D]
        simpa only [eq] using ih R rs rf H hr
      let P := avoid U b H
      have ind : mass p (fun f => P f ∧ fixed (U i) (b i) f) =
          M H * wt p (b i) ^ (U i).card := by
        apply independent
        intro e he f
        have same (j) (hj : j ∈ H) : fixed (U j) (b j) (flip e f) ↔ fixed (U j) (b j) f := by
          have dis : Disjoint (U i) (U j) := by
            obtain ⟨jr,nd⟩ := mem_sdiff.mp hj
            exact Classical.byContradiction fun h => nd (mem_filter.mpr ⟨jr,h⟩)
          have eq (a) (ha : a ∈ U j) : flip e f a = f a := ite_eq_right (by
            intro ea; subst a; exact disjoint_left.mp dis he ha)
          unfold fixed
          grind
        unfold P avoid
        grind
      have step : M R - M S ≤ M H * wt p (b i) ^ (U i).card := by
        rw [← ind]
        unfold M mass
        rw [← sum_sub_distrib]
        refine sum_le_sum fun f _ => ?_
        have mon : avoid U b R f → P f := fun h j hj => h j (hr hj)
        have plus : avoid U b R f → ¬ fixed (U i) (b i) f → avoid U b S f := by
          intro h hn j hj
          by_cases ji : j = i
          · rwa [ji]
          exact h j (mem_erase.mpr ⟨ji,hj⟩)
        have := nn f
        split_ifs <;> grind
      have crit := criterion i (sf hi) D (dr.trans rf) fun j hj => (mem_filter.mp hj).2
      have pr : 0 < ∏ j ∈ D, q j := prod_pos fun j hj => qp j (rf (dr hj))
      have wp : 0 ≤ wt p (b i) := by unfold wt; split <;> linarith
      have xn : 0 ≤ x i := nonneg_of_mul_nonneg_left ((pow_nonneg wp _).trans crit) pr
      have mn : 0 ≤ M H := sum_nonneg fun f _ => by split; exact nn f; exact le_rfl
      have one : M R * q i ≤ M S := by
        have l := step.trans (mul_le_mul_of_nonneg_left crit mn)
        change M R - M S ≤ M H * (x i * ∏ j ∈ D, q j) at l
        unfold q at *
        nlinarith [mul_le_mul_of_nonneg_right lower xn]
      have eq : S \ T = insert i (R \ T) := by ext; simp [R]; grind
      rw [eq,prod_insert (by simp [R]),mul_comm (q i),← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (ih R rs rf T tr) (qp i (sf hi)).le).trans one
  have init : M ∅ = 1 := by
    simp only [M,mass,avoid,notMem_empty,false_implies,implies_true,ite_true]
    rw [← Fintype.prod_sum (fun (_ : E) (a : Bool) => wt p a)]
    simp [wt]
  have pos : 0 < M F := lt_of_lt_of_le (mul_pos (by rw [init]; norm_num)
    (prod_pos fun i hi => qp i (mem_sdiff.mp hi).1)) (bound F (Subset.refl F) ∅ (empty_subset _))
  by_contra! h
  exact pos.ne' (sum_eq_zero fun f _ => ite_eq_right (h f))
end PFive.Random
