import Subthree.RunResponseNear

/-! A second application of the polar comparison transfers the coefficient estimate back to the row space. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

variable [DecidableEq I] [DecidableEq J] {F : Matrix J J ℝ} (s : Spectrum X 1)

lemma polar_action (hf : X * F = X) (Z : Matrix J K ℝ) (M : Matrix I K ℝ) :
    ‖X * Z - s.E 0 * M‖^2 ≤
      2 * (‖Xᵀ * X - F‖ * ‖Z * Zᵀ‖) + 2 * ‖Z - (unitPart s)ᵀ * M‖^2 := by
  have he : X * Z - s.E 0 * M =
      (X - unitPart s) * Z - (-(unitPart s * (Z - (unitPart s)ᵀ * M))) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc,unit_left]
    abel
  rw [he]
  apply (sq_error_matrix _ _).trans
  rw [norm_neg]
  have hu := unit_op s (Z - (unitPart s)ᵀ * M)
  rw [one_mul] at hu
  exact add_le_add (mul_le_mul_of_nonneg_left (right_polar s hf Z) (by norm_num))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by norm_num))

end Subthree.Frob.Residual.Retain
