import Subthree.RunLoebBox

/-! One batch with fixed size implements a finite label event at every graph index. -/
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

variable (G : Bool → R.Scores) (m : Ramsey.Mode) (L : Level R.Row) (S : Set (L.Label × L.Label))

def taggedBatch (i : ℕ) : Ramsey.Batch (R.graph G i) where
  size := Fintype.card S
  box j := R.taggedBox G m L i ((Fintype.equivFin S).symm j).val

lemma batch_total (i : ℕ) (h : Ramsey.Box (R.graph G i) → ℝ) :
    (taggedBatch G m L S i).total h = ∑ a : S, h (R.taggedBox G m L i a.val) :=
  (Fintype.equivFin S).symm.sum_comp (fun a => h (R.taggedBox G m L i a.val))

lemma taggedBatch_hit (M : ℝ) (i : ℕ) :
    (taggedBatch G m L S i).total (fun q => q.hit m.which M) =
      (draws R.rowWeights i).mean (Loeb.masked (region L S) (R.edgeHit G m M) i) := by
  rw [batch_total,region_sum]
  exact sum_congr rfl fun a _ => tagged_hit G m M L i a.val

lemma taggedBatch_mass (i : ℕ) :
    (taggedBatch G m L S i).total Ramsey.Box.mass =
      (draws R.rowWeights i).mean (mark (region L S) i) := by
  rw [batch_total]
  simp_rw [tagged_mass G m]
  have he (E : Event (Pair R.Row)) : Loeb.masked E (fun _ _ => 1) i = mark E i := by
    funext w; simp [Loeb.masked]
  simpa only [he] using (region_sum L S R.rowWeights (fun _ _ => 1) i).symm

end Subthree.Run
