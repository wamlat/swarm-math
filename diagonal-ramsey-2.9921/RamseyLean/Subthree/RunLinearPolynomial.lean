import Subthree.CoarsePackedNorm

/-! The bounded first-order coefficient function acts on the mixed features as the projected normalized graph matrix. -/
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
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)

def linearPolynomial := B.evaluate (coeffColumn h B)

def linearLoss :=
  ‖R.code j i (linearPolynomial h B) - B.proj * R.code j i (R.normalized j i)‖^2

lemma linearLoss_le (hp : BlockPair h B 1 b) :
    linearLoss h B ≤
      2 * ((finiteSplit R.rowWeights H i).law.mean B.delta * √(2*(b+b)+2)) +
      2 * coeffLoss h B := by
  apply B.first_order (R.normalized j i) (R.columnWeights j i) (coeffColumn h B)
  intro a
  have he : coeffColumn h B a = fun v =>
      packCoeff (linBlock h B a v) (quadBlock h B a v) := funext (coeff_blocks h B a)
  rw [he]
  exact packed_pair (hp a).1 (hp a).2

end Subthree.Run
