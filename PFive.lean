module

public import PFive.Sharp

@[expose] public section

namespace PFive

/-- The four edges and six missing edges already imply injectivity.
This identifies the working predicate with exclusion of a five-vertex
induced path with explicitly distinct vertices. -/
theorem free_iff {V : Type} (G : SimpleGraph V) :
    Free G ↔ ¬ ∃ a b c d e, [a,b,c,d,e].Nodup ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj a e ∧
      ¬ G.Adj b d ∧ ¬ G.Adj b e ∧ ¬ G.Adj c e := by
  constructor
  · rintro h ⟨a,b,c,d,e,_,ab,bc,cd,de,ac,ad,ae,bd,be,ce⟩
    exact h a b c d e ab bc cd de ac ad ae bd be ce
  intro h a b c d e ab bc cd de ac ad ae bd be ce
  refine h ⟨a,b,c,d,e,?_,ab,bc,cd,de,ac,ad,ae,bd,be,ce⟩
  have nac : a ≠ c := by rintro rfl; contradiction
  have nad : a ≠ d := by rintro rfl; exact bd ab.symm
  have nae : a ≠ e := by rintro rfl; exact be ab.symm
  have nbd : b ≠ d := by rintro rfl; contradiction
  have nbe : b ≠ e := by rintro rfl; exact ce bc.symm
  have nce : c ≠ e := by rintro rfl; contradiction
  simp [ab.ne,bc.ne,cd.ne,de.ne,nac,nad,nae,nbd,nbe,nce]

end PFive
