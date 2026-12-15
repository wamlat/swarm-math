import Subthree.RunLoebLimits

/-! The overlap and every encoded score operator have a finite sample limit. -/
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

lemma flatten_square {S : R.Scores}
    (h : Bounded (fun i => ‖R.squareCode i (S i)‖)) :
    Square (draws R.rowWeights) (flatten S) := by
  have he (i : ℕ) : (draws R.rowWeights i).mean (fun w => flatten S i w ^ 2) =
      ‖R.squareCode i (S i)‖ * ‖R.squareCode i (S i)‖ := by
    rw [← sq,squareCode,encode_norm,Mixed.err]
    exact (Wick.squared_mean (R.rowWeights i) (fun u v => S i u v ^ 2)).trans
      (Weights.avg_rows _ _)
  unfold Square
  simp only [he]
  exact h.mul h

lemma kernel_square (R : Run P) (D : RowOp R.Row R.pwr) :
    Square (draws R.rowWeights) (flatten (R.kernel D)) := by
  apply flatten_square
  simp only [squareCode,R.kernel_encode]
  exact D.rep.controlled

lemma overlap_square (R : Run P) (j : Bool) :
    Square (draws R.rowWeights) (flatten (R.overlapScore j)) :=
  flatten_square (R.overlap_code_bound j)

lemma regular_score_square (R : Run P) (E : Projector R.Row) (j : Bool) :
    Square (draws R.rowWeights) (flatten (R.regularScore E j)) :=
  R.kernel_square _

end Subthree.Run
