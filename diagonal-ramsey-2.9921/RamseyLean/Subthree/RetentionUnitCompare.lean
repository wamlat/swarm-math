import Subthree.RetentionUnitRange

/-! Comparison with an arbitrary reference projection on the coordinate side of the mixed map. -/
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

lemma fixed_unit (hf : X * F = X) : unitPart s * F = unitPart s := by
  rw [unitPart,whitening,← s.commute (multiplier 0),Matrix.mul_assoc,hf]

lemma right_fixes : X * retained s 0 = X := by
  rw [retained,← s.commute (sharp 0)]
  exact range_fixes s

lemma right_projection : IsProj (retained s 0) := by
  refine ⟨s.q.symm _,?_⟩
  rw [← unit_right,Matrix.mul_assoc,← Matrix.mul_assoc (unitPart s),unit_left,
    unitPart,← Matrix.mul_assoc (s.E 0),range_fixes]

lemma right_compare (hf : X * F = X) :
    ‖Xᵀ * X - retained s 0‖ ≤ ‖Xᵀ * X - F‖ := by
  have hq : retained s 0 * F = retained s 0 := by
    rw [← unit_right,Matrix.mul_assoc,fixed_unit s hf]
  have ht := (right_projection s).bound (Xᵀ * X - F)
  have he : retained s 0 * Xᵀ = Xᵀ := by
    rw [← (right_projection s).symm,← Matrix.transpose_mul,right_fixes]
  rwa [Matrix.mul_sub,← Matrix.mul_assoc,he,hq,one_mul] at ht

end Subthree.Frob.Residual.Retain
