import Subthree.RetentionUnitCompare

/-! The discrepancy of the row Gram matrix from the exact projection does not exceed the discrepancy of the coordinate covariance. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Localize (whitening retained multiplier)
variable [DecidableEq I] [DecidableEq J] {F : Matrix J J ℝ} (s : Spectrum X 1)

lemma unit_commute :
    unitPart s * (Xᵀ*X) = (X*Xᵀ) * unitPart s := by
  have h := s.col
  rw [one_smul] at h
  have he : whitening s 0 * (Xᵀ*X) = (Xᵀ*X) * whitening s 0 := by
    rw [← h,whitening,← Axes.mul,← Axes.mul]
    congr 1
    funext i
    exact mul_comm _ _
  rw [unitPart,Matrix.mul_assoc,he]
  simp only [Matrix.mul_assoc]

lemma gram_compare (hf : X * F = X) :
    ‖X*Xᵀ - s.E 0‖ ≤ ‖Xᵀ*X - F‖ := by
  have hg : X*Xᵀ*s.E 0 = X*Xᵀ := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,(s.isProj _).symm] using
      congrArg Matrix.transpose (range_gram s)
  have he : unitPart s * (Xᵀ*X-F) * (unitPart s)ᵀ = X*Xᵀ - s.E 0 := by
    rw [Matrix.mul_sub,unit_commute,fixed_unit s hf,Matrix.sub_mul,Matrix.mul_assoc,
      unit_left,hg]
  rw [← he]
  apply (Op.right (Op.transpose (unit_op s) zero_le_one) zero_le_one _).trans
  rw [one_mul]
  exact (unit_op s _).trans_eq (one_mul _)

end Subthree.Frob.Residual.Retain
