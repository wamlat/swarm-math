import Subthree.LoebFiniteBox

/-! Reindex each observed label pair as a rectangle of the original Ramsey frame. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}

def indices (R : Run P) (E : Event R.Row) (i : ℕ) :=
  (Loeb.fin E i).image (R.x i).rows.symm

lemma rowSet_indices (E : Event R.Row) (i : ℕ) :
    R.rowSet i (R.indices E i) = Loeb.fin E i := by
  simp [rowSet,indices,image_image]

def taggedBox (R : Run P) (G : Bool → R.Scores) (m : Ramsey.Mode)
    (L : Level R.Row) (i : ℕ) (a : L.Label × L.Label) : Ramsey.Box (R.graph G i) :=
  R.fullBox G m i (R.indices (L.event a.1) i) (R.indices (L.event a.2) i)

def edgeHit (R : Run P) (G : Bool → R.Scores) (m : Ramsey.Mode) (M : ℝ)
    (i : ℕ) (w : Pair R.Row i) := R.hitScore m.which (R.modeScore G m) M i w.1 w.2

lemma tagged_hit (G : Bool → R.Scores) (m : Ramsey.Mode) (M : ℝ)
    (L : Level R.Row) (i : ℕ) (a : L.Label × L.Label) :
    (R.taggedBox G m L i a).hit m.which M =
      (draws R.rowWeights i).mean (Loeb.masked (Loeb.rectangle L a) (R.edgeHit G m M) i) := by
  rw [taggedBox,full_hit,rowSet_indices,rowSet_indices]
  exact (finite_box R.rowWeights _ _ (R.hitScore _ _ _) _).symm

lemma tagged_mass (G : Bool → R.Scores) (m : Ramsey.Mode)
    (L : Level R.Row) (i : ℕ) (a : L.Label × L.Label) :
    (R.taggedBox G m L i a).mass =
      (draws R.rowWeights i).mean (mark (Loeb.rectangle L a) i) := by
  rw [taggedBox,full_mass,rowSet_indices,rowSet_indices]
  exact (finite_mass R.rowWeights _ _ _).symm

end Subthree.Run
