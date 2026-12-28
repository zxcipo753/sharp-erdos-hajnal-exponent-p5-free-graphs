module

public import PFive.Plan

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace PFive
variable {V J : Type} {G : SimpleGraph V} {s m C : Finset V} {A : V → J → Prop}

variable {p : V}

def outer (s m : Finset V) (p : V) := insert p (s \ m)

def restrictAt (A : V → J → Prop) (m : Finset V) (p v : V) (j : J) :=
  if v = p then Covers A m j else A v j

def replaceAt (d : V → ℝ) (p : V) (r : ℝ) (v : V) := if v = p then r else d v

theorem outer_sub (ms : m ⊆ s) (hp : p ∈ m) : outer s m p ⊆ s :=
  insert_subset (ms hp) sdiff_subset

theorem off {x : V} (hx : x ∈ outer s m p) (ne : x ≠ p) : x ∉ m :=
  (mem_sdiff.mp ((mem_insert.mp hx).resolve_left ne)).2

theorem outer_uniform (ms : m ⊆ s) (hp : p ∈ m) (md : ModuleOn G s m)
    (h : Uniform G s A) : Uniform G (outer s m p) (restrictAt A m p) := by
  intro j x hx ax y hy ay xy z hz nz zx
  have sub := outer_sub ms hp
  have liftA (v) (av : restrictAt A m p v j) : A v j := by
    unfold restrictAt at av
    split at av
    · subst v; exact av p hp
    exact av
  by_cases zp : z = p
  · subst z
    simp only [restrictAt,eq_self,ite_true,Covers] at nz
    push Not at nz
    obtain ⟨w,hw,nw⟩ := nz
    have xp : x ≠ p := zx.ne.symm
    have yp : y ≠ p := by intro e; subst y; simp [restrictAt] at ay; exact nw (ay w hw)
    have xw := md x (sub hx) (off hx xp) p hp w hw zx.symm
    have wy := h j x (sub hx) (liftA x ax) y (sub hy) (liftA y ay) xy w (ms hw) nw xw.symm
    exact (md y (sub hy) (off hy yp) w hw p hp wy.symm).symm
  exact h j x (sub hx) (liftA x ax) y (sub hy) (liftA y ay) xy z (sub hz)
    (by simpa [restrictAt,zp] using nz) zx

theorem joinClique {D E : Finset V} (cd : Clique G D) (ce : Clique G E)
    (e : ∀ x ∈ D, ∀ y ∈ E, G.Adj x y) : Clique G (D ∪ E) := by
  intro x hx y hy ne
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
  · exact cd x h y k ne
  · exact e x h y k
  · exact (e y k x h).symm
  · exact ce x h y k ne

variable [Fintype J] {d : V → ℝ} {c : J → ℝ} {r : ℝ}

theorem outer_cut (ms : m ⊆ s) (hp : p ∈ m) (bl : Block G s m A)
    (hc : ∀ j, 0 ≤ c j) (cut : Cut G s A d c)
    {D : Finset V} (dm : D ⊆ m) (cd : Clique G D)
    (eq : (∑ v ∈ D, d v) - available A (localCap A m c) D = r) :
    Cut G (outer s m p) (restrictAt A m p) (replaceAt d p r) c := by
  intro C co cc
  have cs := co.trans (outer_sub ms hp)
  by_cases pc : p ∈ C
  · let E := C.erase p
    have es : E ⊆ s := (erase_subset _ _).trans cs
    have out (v) (hv : v ∈ E) : v ∉ m := off (co (mem_erase.mp hv).2) (mem_erase.mp hv).1
    have cross (x) (hx : x ∈ D) (v) (hv : v ∈ E) : G.Adj x v :=
      (bl.1 v (es hv) (out v hv) p hp x (dm hx)
        (cc v (mem_erase.mp hv).2 p pc (mem_erase.mp hv).1)).symm
    have dis : Disjoint D E := disjoint_left.mpr fun _ hx he => out _ he (dm hx)
    have step := cut (D ∪ E) (union_subset (dm.trans ms) es)
      (joinClique cd (cc.sub (erase_subset _ _)) cross)
    rw [sum_union dis] at step
    have cost : available A c (D ∪ E) ≤
        available A (localCap A m c) D + available (restrictAt A m p) c C := by
      unfold available
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have hj := hc j
      have one : hits A (D ∪ E) j → (hits A D j ∧ ¬ Covers A m j) ∨
          hits (restrictAt A m p) C j := by
        intro hh
        by_cases cov : Covers A m j
        · exact .inr ⟨p,pc,by simpa [restrictAt] using cov⟩
        obtain ⟨v,hv,av⟩ := hh
        rcases mem_union.mp hv with vd|ve
        · exact .inl ⟨⟨v,vd,av⟩,cov⟩
        exact .inr ⟨v,(mem_erase.mp ve).2,by simpa [restrictAt,(mem_erase.mp ve).1] using av⟩
      unfold localCap
      split_ifs <;> grind
    have lhs : ∑ v ∈ C, replaceAt d p r v = (∑ v ∈ E, d v) + r := by
      rw [← sum_erase_add _ _ pc]
      exact congrArg₂ (· + ·) (sum_congr rfl fun v hv => ite_eq_right (mem_erase.mp hv).1)
        (ite_eq_left rfl)
    linarith
  have eqd : ∑ v ∈ C, replaceAt d p r v = ∑ v ∈ C, d v :=
    sum_congr rfl fun v hv => ite_eq_right (by rintro rfl; contradiction)
  rw [eqd]
  refine (cut C cs cc).trans (le_of_eq ?_)
  unfold available
  apply sum_congr rfl
  intro j _
  have hh : hits A C j ↔ hits (restrictAt A m p) C j := by
    unfold hits restrictAt
    grind
  simp [hh]

theorem glue (_ms : m ⊆ s) (hp : p ∈ m) (bl : Block G s m A)
    (_hc : ∀ j, 0 ≤ c j) {u : V → Option J → ℝ} {t : V → J → ℝ}
    (inner : Plan G m (inside A) d (budget A m c r) u)
    (ext : Plan G (outer s m p) (restrictAt A m p) (replaceAt d p r) c t) :
    ∃ x, Plan G s A d c x := by
  have po : p ∈ outer s m p := mem_insert_self _ _
  have eo (v) (hv : v ∈ s) (nv : v ∉ m) : v ∈ outer s m p :=
    mem_insert_of_mem (mem_sdiff.mpr ⟨hv,nv⟩)
  have zero (j) (h : ¬ Covers A m j) : t p j = 0 :=
    ext.supp _ po j (by simpa [restrictAt] using h)
  let f (v : V) := u v none / r
  have nn (v) (hv : v ∈ m) : 0 ≤ u v none := inner.nn v hv none
  have ub (v) (hv : v ∈ m) : u v none ≤ r := by
    simpa [budget] using inner.cols _ (singleton_subset_iff.mpr hv) (singleClique v) none
  have rn := (nn p hp).trans (ub p hp)
  have fn (v) (hv : v ∈ m) : 0 ≤ f v := div_nonneg (nn v hv) rn
  let x (v : V) (j : J) := if v ∈ m then u v (some j) + f v * t p j else t v j
  have supp (v) (hv : v ∈ s) (j) (av : ¬ A v j) : x v j = 0 := by
    by_cases vm : v ∈ m
    · simp [x,vm,inner.supp v vm (some j) av,zero j (fun cov => av (cov v vm))]
    have vp : v ≠ p := by grind
    simpa [x,vm] using ext.supp v (eo v hv vm) j (by simpa [restrictAt,vp] using av)
  refine ⟨x,?_,supp,?_,?_⟩
  · intro v hv j
    unfold x
    split
    · exact add_nonneg (inner.nn v ‹_› _) (mul_nonneg (fn v ‹_›) (ext.nn p po j))
    exact ext.nn v (eo v hv ‹_›) j
  · intro v hv
    by_cases vm : v ∈ m
    · simp only [x,vm,ite_true,sum_add_distrib,← mul_sum]
      have b := inner.rows v vm
      rw [Fintype.sum_option,add_comm] at b
      refine b.trans (add_le_add le_rfl ?_)
      have br : r ≤ ∑ j, t p j := by simpa [replaceAt] using ext.rows p po
      refine le_trans ?_ (mul_le_mul_of_nonneg_left br (fn v vm))
      rcases rn.eq_or_lt with h|h
      · have := ub v vm; rw [← h,mul_zero]; linarith
      exact (div_mul_cancel₀ _ h.ne').ge
    have vp : v ≠ p := by grind
    simpa [x,vm,replaceAt,vp] using ext.rows v (eo v hv vm)
  · intro C cs cc j
    let D := C ∩ m
    let E := C \ m
    have dm : D ⊆ m := inter_subset_right
    have dc : D ⊆ C := inter_subset_left
    have ec : E ⊆ C := sdiff_subset
    have es : E ⊆ outer s m p := fun v hv => eo v (cs (ec hv)) (mem_sdiff.mp hv).2
    have te : ∑ v ∈ E, x v j = ∑ v ∈ E, t v j :=
      sum_congr rfl fun v hv => ite_eq_right (mem_sdiff.mp hv).2
    rw [← sum_inter_add_sum_sdiff C m,te]
    have be := ext.cols E es (cc.sub ec) j
    by_cases hit : hits A D j
    · obtain ⟨a,ha,aa⟩ := hit
      have cross (v) (hv : v ∈ E) : G.Adj a v :=
        cc a (dc ha) v (ec hv) (by intro e; subst v; exact (mem_sdiff.mp hv).2 (dm ha))
      have dx : ∑ v ∈ D, x v j =
          (∑ v ∈ D, u v (some j)) + ((∑ v ∈ D, u v none) / r) * t p j := by
        rw [div_eq_mul_inv, sum_mul, sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun v hv => ?_
        simp [x,dm hv,f,div_eq_mul_inv]
      rw [dx]
      have bj : ∑ v ∈ D, u v (some j) ≤ localCap A m c j :=
        inner.cols D dm (cc.sub dc) (some j)
      by_cases cov : Covers A m j
      · have pe : p ∉ E := fun h => (mem_sdiff.mp h).2 hp
        have ce : Clique G (insert p E) := by
          have he (v) (hv : v ∈ E) : G.Adj v p :=
            bl.1 v (cs (ec hv)) (mem_sdiff.mp hv).2 a (dm ha) p hp (cross v hv).symm
          intro v hv w hw ne
          rcases mem_insert.mp hv with rfl|h <;> rcases mem_insert.mp hw with rfl|k
          · contradiction
          · exact (he _ k).symm
          · exact he _ h
          · exact cc _ (ec h) _ (ec k) ne
        have b := ext.cols _ (insert_subset po es) ce j
        rw [sum_insert pe] at b
        have bd : ∑ v ∈ D, u v none ≤ r := inner.cols D dm (cc.sub dc) none
        have mult := mul_le_of_le_one_left (ext.nn p po j) (div_le_one_of_le₀ bd rn)
        simp [localCap,cov] at bj
        linarith
      have z : ∑ v ∈ E, t v j = 0 := by
        refine sum_eq_zero fun v hv => ext.supp v (es hv) j ?_
        have vp : v ≠ p := by intro e; subst v; exact (mem_sdiff.mp hv).2 hp
        simp only [restrictAt,vp,ite_false]
        exact fun av => cov (bl.2 j a (dm ha) aa v (cs (ec hv)) (mem_sdiff.mp hv).2 av (cross v hv))
      simpa [zero j cov,z,localCap,cov] using bj
    have z : ∑ v ∈ D, x v j = 0 := sum_eq_zero fun v hv =>
      supp v (cs (dc hv)) j (fun av => hit ⟨v,hv,av⟩)
    rw [z, zero_add]
    exact be
end PFive
