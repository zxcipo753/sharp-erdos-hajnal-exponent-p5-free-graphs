module

public import PFive.Color
public import PFive.Ramsey
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s m C : Finset V} {A : V → J → Prop}

theorem stable_compl (G : SimpleGraph V) : Stable Gᶜ = Clique G := by
  funext C
  apply propext
  constructor
  · intro h x hx y hy ne
    exact Classical.byContradiction fun na => h x hx y hy ⟨ne,na⟩
  intro h x hx y hy e
  exact e.2 (h x hx y hy e.1)

theorem clique_compl (G : SimpleGraph V) : Clique Gᶜ = Stable G := by
  rw [← stable_compl,compl_compl]

theorem noPath (small : ∀ S, Stable G S → S.card ≤ 2) : Free G := by
  intro a b c d e ab bc cd _ ac ad ae _ be ce
  have ne : a ≠ c := by intro h; rw [h] at ad; contradiction
  have ne' : a ≠ e := by intro h; subst e; exact be ab.symm
  have ne'' : c ≠ e := by intro h; subst e; contradiction
  have st : Stable G {a,c,e} := by
    have ca : ¬ G.Adj c a := fun h => ac h.symm
    have ea : ¬ G.Adj e a := fun h => ae h.symm
    have ec : ¬ G.Adj e c := fun h => ce h.symm
    simp [Stable,ca,ac,ea,ae,ec,ce]
  have bound := small _ st
  simp [ne,ne',ne''] at bound

def blow (G : SimpleGraph V) (r : ℕ) : SimpleGraph (V × Fin r) where
  Adj u v := G.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

theorem blow_free (h : Free G) (r : ℕ) : Free (blow G r) :=
  fun a b c d e => h a.1 b.1 c.1 d.1 e.1

theorem blow_bound {r : ℕ} (ss : ∀ S, Stable G S → S.card ≤ 2)
    (cs : ∀ S, Clique G S → S.card < r) :
    (∀ S, Stable (blow G r) S → S.card ≤ 2*r) ∧
    (∀ S, Clique (blow G r) S → S.card < r) := by
  constructor
  · intro S st
    have b : Stable G (S.image Prod.fst) := by
      intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact st a ha b hb
    have sub : S ⊆ (S.image Prod.fst) ×ˢ (univ : Finset (Fin r)) :=
      fun v hv => mem_product.mpr ⟨mem_image_of_mem _ hv,mem_univ _⟩
    refine (card_le_card sub).trans ?_
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (ss _ b)
  intro S cl
  have inj : Set.InjOn Prod.fst (S : Set (V × Fin r)) := by
    intro u hu v hv eq
    exact Classical.byContradiction fun ne => (show G.Adj u.1 v.1 from cl u hu v hv ne).ne eq
  rw [← card_image_of_injOn inj]
  apply cs
  intro x hx y hy ne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact cl _ ha _ hb (by rintro rfl; contradiction)

variable [Fintype V]
def alpha (G : SimpleGraph V) := alphaWeight G (fun _ => 1)
def omega (G : SimpleGraph V) := omegaWeight G (fun _ => 1)
def hom (G : SimpleGraph V) := max (alpha G) (omega G)

theorem hom_compl (G : SimpleGraph V) : hom Gᶜ = hom G := by
  unfold hom alpha alphaWeight omega omegaWeight
  rw [stable_compl,clique_compl,max_comm]

theorem unit_max (P : Finset V → Prop) (emp : P ∅) :
    (∃ S, P S ∧ (S.card : ℝ) = peak univ P (fun _ => 1)) ∧
    ∀ S, P S → (S.card : ℝ) ≤ peak univ P (fun _ => 1) := by
  obtain ⟨⟨S,_,ps,eq⟩,mx⟩ := peak_max emp univ (fun _ => 1)
  exact ⟨⟨S,ps,by simpa using eq⟩,fun T pt => by simpa using mx T (subset_univ _) pt⟩

theorem positive (G : SimpleGraph V) (hv : 1 ≤ Fintype.card V) :
    1 ≤ alpha G ∧ 1 ≤ omega G := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hv
  constructor
  · simpa [alpha,alphaWeight] using (unit_max (Stable G) (by simp [Stable])).2 {v} (by simp [Stable])
  simpa [omega,omegaWeight] using (unit_max (Clique G) emptyClique).2 {v} (singleClique v)

theorem unit_bound (h : Free G) : (Fintype.card V : ℝ) ≤ alpha G * omega G ^ 2 := by
  simpa [alpha,omega] using (coloring h (fun _ => 1) (by simp)).2 (fun _ => 1) (by simp)

theorem small_graph (k : ℕ) (hk : 12 ≤ k) :
    ∃ F : SimpleGraph (Fin ((2 ^ k)^2)), Free F ∧
      (∀ S, Stable F S → S.card ≤ 2) ∧ (∀ S, Clique F S → S.card < 256 * k * 2 ^ k) := by
  obtain ⟨T,a,b⟩ := ramsey k hk
  have ss : ∀ S, Stable Tᶜ S → S.card ≤ 2 := by rw [stable_compl]; exact a
  exact ⟨Tᶜ,noPath ss,ss,by rw [clique_compl]; exact b⟩

theorem examples (k : ℕ) (hk : 12 ≤ k) :
    ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
      Free G ∧ Fintype.card V = 256*k*2^(3*k) ∧ hom G ≤ (512:ℝ)*k*2^k := by
  obtain ⟨F,h,ss,cs⟩ := small_graph k hk
  let r := 256*k*2^k
  obtain ⟨a,b⟩ := blow_bound ss cs
  refine ⟨_,inferInstance,blow F r,blow_free h r,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm 3 k,pow_mul]
    unfold r
    ring
  obtain ⟨S,hs,es⟩ := (unit_max (Stable (blow F r)) (by simp [Stable])).1
  obtain ⟨C,hc,ec⟩ := (unit_max (Clique (blow F r)) emptyClique).1
  unfold hom alpha alphaWeight omega omegaWeight
  rw [← es,← ec]
  have sa : (S.card : ℝ) ≤ 2*(256*(k:ℝ)*2^k) := by exact_mod_cast a S hs
  have cb : (C.card : ℝ) < 256*(k:ℝ)*2^k := by exact_mod_cast b C hc
  exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) C.card])
end PFive
