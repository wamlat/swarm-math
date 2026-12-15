import Subthree.CoarseWhitenedError

/-! Averaged error from taking the raw moments on the ancestor but whitening them on the current cell. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}

def packedError (h : H.Finer D) (B : R.CellCharts Z j y δ H i) :=
  (finiteSplit R.rowWeights H i).law.mean fun a =>
    (R.columnWeights j i).mean fun v =>
      ‖B.packed (R.normalized j i) ((finiteSplit R.rowWeights D i).part (parent h a)) a v -
        B.packed (R.normalized j i) ((finiteSplit R.rowWeights H i).part a) a v‖^2

lemma packed_bound (h : H.Finer D) (B : R.CellCharts Z j y δ H i) :
    packedError h B ≤
      (1/δ) * R.coarseError j (R.pieceVectors Z j) h i +
      (1/δ)^2 * R.coarseError j (tensorRows y y) h i := by
  rw [coarseError,coarseError,← Weights.mean_scale,← Weights.mean_scale,← Weights.mean_add]
  apply Weights.mean_mono
  intro a
  rw [← Weights.mean_scale,← Weights.mean_scale,← Weights.mean_add]
  exact (R.columnWeights j i).mean_mono (B.packed_dist _ _ _ a)

end Subthree.Run
