import Subthree.RunCaptureSplit

/-! The linear estimate for the Gaussian remainder uses the original positive graph kernel. -/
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

theorem capture_remainder (h : R.ThreePieces E F Z) (j : Bool) :
    ∀ᶠ i in U, ∀ (δ : ℝ) (A : Type) [Fintype A] (D : Split (R.rowWeights i) A)
      (x : R.Row i → Vec (R.quadIndex i))
      (B : Coordinates D x (R.pieceVectors Z j i) (R.pwr i) δ),
      ‖(R.part Z j).rep.val i - (R.part Z j).rep.val i * B.proj‖^2 ≤ (2/R.c)^2 * δ := by
  filter_upwards [(h.regime j).prior] with i hi δ A _ D x B
  have hh := B.capture_linear hi.size
  rwa [R.piece_gram,R.kernel_encode,Matrix.mul_sub,Matrix.mul_one] at hh

theorem capture_quadratic (h : R.ThreePieces E F Z) (j : Bool) (he : 0 < ε) :
    ∃ y : ∀ i, R.Row i → Vec (R.quadIndex i), Quad.Family R.rowWeights R.pwr y ∧
      ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in U, ∀ δ : ℝ, 0 < δ → δ ≤ b →
        Captures (R.part F j) R.rowWeights y (R.pieceVectors Z j) δ ε i :=
  uniform_quadratic (h.2 j).second_mem R.pwr_limit (Quad.room R.pwr_limit) he _

end Subthree.Run
