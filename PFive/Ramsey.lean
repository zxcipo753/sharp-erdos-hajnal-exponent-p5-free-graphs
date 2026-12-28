module

public import PFive.Bounds
public import PFive.Graph

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PFive
namespace Random

variable {V : Type} [Fintype V]

def pairs (S : Finset V) := S.powersetCard 2

theorem triangle_count (S : Finset V) (D : Finset (Finset V))
    (dep : ∀ T ∈ D, ¬ Disjoint (pairs S) (pairs T)) :
    (D.filter fun T => T.card = 3).card ≤ S.card.choose 2 * Fintype.card V := by
  let ext (e : Finset V) := univ.image (fun v : V => insert v e)
  have sub : (D.filter fun T => T.card = 3) ⊆ (pairs S).biUnion ext := by
    intro T ht
    obtain ⟨td,tc⟩ := mem_filter.mp ht
    obtain ⟨e,he,et⟩ := not_disjoint_iff.mp (dep _ td)
    obtain ⟨sub,ec⟩ := mem_powersetCard.mp et
    have one : (T \ e).card = 1 := by rw [card_sdiff_of_subset sub,tc,ec]
    obtain ⟨v,hv⟩ := card_eq_one.mp one
    have eq : insert v e = T := by rw [← singleton_union,← hv,sdiff_union_of_subset sub]
    exact mem_biUnion.mpr ⟨e,he,mem_image.mpr ⟨v,mem_univ _,eq⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have l (e : Finset V) : (ext e).card ≤ Fintype.card V := card_image_le.trans (by simp)
  simpa [pairs] using sum_le_sum (s := pairs S) (fun e _ => l e)

theorem avoid_bad (k m r : ℕ) (hk : 12 ≤ k) (hm : m = 2 ^ k) (hr : r = 256 * k * m)
    (size : Fintype.card V = m ^ 2) :
    ∃ f : Finset V → Bool, (∀ S : Finset V, S.card = 3 → ¬ fixed (pairs S) true f) ∧
      (∀ S : Finset V, S.card = r → ¬ fixed (pairs S) false f) := by
  let p : ℝ := 1 / (10 * m)
  let t := 2 * p^3
  let y := exp (-4 * k * r)
  let F := (univ : Finset V).powersetCard 3 ∪ univ.powersetCard r
  let x (S : Finset V) := if S.card = 3 then t else y
  let b (S : Finset V) := decide (S.card = 3)
  obtain ⟨kr,rl,pp,pu,tu,tri,sta,prob⟩ := parameters k m r hk (by rw [hm]; exact Nat.one_le_pow _ _ (by decide)) hr p rfl
  have rare' : ((m^2 : ℕ).choose r : ℝ) * y ≤ 1/16 := by rw [hm]; exact rare k r kr
  have yp : 0 < y := exp_pos _
  have yu : y ≤ 1/2 := by
    unfold y
    rw [show (-4 : ℝ) * k * r = -(4 * k * r) by ring,exp_neg,
      inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (4 * k * r)]
  have tp : 0 < t := by unfold t; positivity
  have range (S) : 0 ≤ x S ∧ x S ≤ 1/2 := by unfold x t; split <;> constructor <;> linarith
  have sizes (S) (sf : S ∈ F) : S.card = 3 ∨ S.card = r := by
    simpa [F,mem_powersetCard] using sf
  have crit (S) (sf : S ∈ F) (D) (df : D ⊆ F)
      (dep : ∀ T ∈ D, ¬ Disjoint (pairs S) (pairs T)) :
      wt p (b S) ^ (pairs S).card ≤ x S * ∏ T ∈ D, (1 - x T) := by
    have a := triangle_count S D dep
    rw [size] at a
    have l : (D.filter fun T => T.card ≠ 3).card ≤ (m^2).choose r := by
      rw [← size,← card_univ,← card_powersetCard]
      exact card_le_card fun T ht => mem_powersetCard.mpr
        ⟨subset_univ _, (sizes T (df (mem_filter.mp ht).1)).resolve_left (mem_filter.mp ht).2⟩
    have bound : ∑ T ∈ D, x T ≤ (S.card.choose 2 : ℝ) * (m:ℝ)^2 * t + 1/16 := by
      rw [← sum_filter_add_sum_filter_not D (fun T => T.card = 3)]
      apply add_le_add
      · have eq : ∑ T ∈ D with T.card = 3, x T = ∑ _T ∈ D.filter (fun T => T.card = 3), t :=
          sum_congr rfl fun _ ht => ite_eq_left (mem_filter.mp ht).2
        rw [eq,sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ tp.le
        exact_mod_cast a
      have eq : ∑ T ∈ D with ¬ T.card = 3, x T = ∑ _T ∈ D.filter (fun T => T.card ≠ 3), y :=
        sum_congr rfl fun _ ht => ite_eq_right (mem_filter.mp ht).2
      rw [eq,sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) yp.le).trans rare'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (product_bound x D fun j _ => range j) (range S).1)
    have pair : (pairs S).card = S.card.choose 2 := card_powersetCard _ _
    rw [pair]
    rcases sizes S sf with h|h
    · rw [h,show (3:ℕ).choose 2 = 3 by decide] at bound ⊢
      have bd : ∑ T ∈ D, x T ≤ 1/4 := bound.trans (by norm_num; exact tri)
      have ex := add_one_le_exp (-2 * ∑ T ∈ D, x T)
      have ee : 1/2 ≤ exp (-2 * ∑ T ∈ D, x T) := by linarith
      simp only [b,h,decide_true,wt,ite_true,x,t]
      nlinarith [mul_le_mul_of_nonneg_left ee (pow_nonneg pp.le 3)]
    · have ne : S.card ≠ 3 := by omega
      rw [h] at bound
      have bd := bound.trans sta
      have xe : x S = y := ite_eq_right ne
      have we : wt p (b S) = 1-p := by simp [wt,b,ne]
      rw [xe,we,h]
      refine prob.trans ?_
      unfold y
      rw [← exp_add,exp_le_exp]
      linarith
  obtain ⟨f,hf⟩ := lll p pp.le pu F pairs b x (fun S _ => by linarith [(range S).2]) crit
  refine ⟨f,fun S hs => ?_,fun S hs => ?_⟩
  · simpa [b,hs] using hf S (mem_union_left _ (mem_powersetCard.mpr ⟨subset_univ _,hs⟩))
  · have ne : S.card ≠ 3 := by omega
    simpa [b,ne] using hf S (mem_union_right _ (mem_powersetCard.mpr ⟨subset_univ _,hs⟩))

end Random
open Random

/-- Lemma 4.1. The first bound is triangle-freeness. -/
theorem ramsey (k : ℕ) (hk : 12 ≤ k) :
    ∃ T : SimpleGraph (Fin ((2 ^ k)^2)),
      (∀ S, Clique T S → S.card ≤ 2) ∧ (∀ S, Stable T S → S.card < 256 * k * 2 ^ k) := by
  let V := Fin ((2 ^ k)^2)
  obtain ⟨f,tri,sta⟩ := avoid_bad (V := V) k (2^k) _ hk rfl rfl (Fintype.card_fin _)
  let T : SimpleGraph V := {
    Adj := fun u v => u ≠ v ∧ f {u,v} = true
    symm := by constructor; intro u v h; exact ⟨Ne.symm h.1,by rw [pair_comm]; exact h.2⟩
    loopless := ⟨fun x h => h.1 rfl⟩ }
  refine ⟨T,?_,?_⟩
  · intro S cs
    by_contra! h
    obtain ⟨D,ds,dc⟩ := exists_subset_card_eq (show 3 ≤ S.card from h)
    apply tri D dc
    intro e he
    obtain ⟨ed,ec⟩ := mem_powersetCard.mp he
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp ec
    exact (cs a (ds (ed (by simp))) b (ds (ed (by simp))) ne).2
  intro S ss
  by_contra! h
  obtain ⟨D,ds,dc⟩ := exists_subset_card_eq h
  apply sta D dc
  intro e he
  obtain ⟨ed,ec⟩ := mem_powersetCard.mp he
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp ec
  exact Bool.eq_false_iff.mpr fun t =>
    ss a (ds (ed (by simp))) b (ds (ed (by simp))) ⟨ne,t⟩
end PFive
