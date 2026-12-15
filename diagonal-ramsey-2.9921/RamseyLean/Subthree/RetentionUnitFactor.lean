import Subthree.RetentionQuadraticCapture

/-! The spectral cutoff at zero gives the partial isometry in the polar factorization, including zero singular values. -/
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

def unitPart {X : Matrix I J ℝ} (s : Spectrum X 1) := X * whitening s 0

lemma multiplier_zero (x : ℝ) : multiplier 0 x ^ 2 * x = sharp 0 x := by
  unfold multiplier sharp
  split
  · next hx => rw [div_pow,Real.sq_sqrt hx.le,one_pow,one_div,inv_mul_cancel₀ hx.ne']
  simp

lemma unit_right : (unitPart s)ᵀ * unitPart s = retained s 0 := by
  unfold unitPart whitening retained
  simpa only [one_smul,multiplier_zero] using s.col_sandwich (fun j => multiplier 0 (s.e j))

lemma unit_left : unitPart s * (unitPart s)ᵀ = s.E 0 := by
  unfold unitPart whitening
  rw [← s.commute (multiplier 0)]
  simpa only [one_smul,multiplier_zero,Spectrum.E] using
    s.row_sandwich (fun i => multiplier 0 (s.d i))

lemma unit_op : Op (unitPart s) 1 := by
  intro _ _ D
  have hg : Op ((unitPart s) * (unitPart s)ᵀ) 1 := by
    rw [unit_left]
    exact (s.isProj _).bound
  have ht : Op (unitPart s)ᵀ (√1) := by
    apply Op.of_gram zero_le_one
    rw [Matrix.transpose_transpose]
    exact @hg
  simpa only [Matrix.transpose_transpose, Real.sqrt_one] using Op.transpose ht (by positivity) D

end Subthree.Frob.Residual.Retain
