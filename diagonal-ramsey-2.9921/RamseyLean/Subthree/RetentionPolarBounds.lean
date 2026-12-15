import Subthree.RetentionSingularError

/-! Both product estimates for the polar approximation, uniform in the choice and size of the extra matrix. -/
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

lemma right_polar (hf : X * F = X) (D : Matrix J K ℝ) :
    ‖(X-unitPart s)*D‖^2 ≤ ‖Xᵀ*X-F‖ * ‖D*Dᵀ‖ := by
  have he := cross (X-unitPart s) Dᵀ
  rw [Matrix.transpose_transpose] at he
  rw [he]
  exact (inner_le _ _).trans (mul_le_mul_of_nonneg_right
    ((unit_error s).trans (right_compare s hf)) (norm_nonneg _))

lemma left_polar (hf : X * F = X) (D : Matrix I K ℝ) :
    ‖(X-unitPart s)ᵀ*D‖^2 ≤ ‖Xᵀ*X-F‖ * ‖D*Dᵀ‖ := by
  have he := cross (X-unitPart s)ᵀ Dᵀ
  rw [Matrix.transpose_transpose,Matrix.transpose_transpose] at he
  rw [he]
  apply (inner_le _ _).trans
  rw [gram_norm (X-unitPart s)]
  exact mul_le_mul_of_nonneg_right ((unit_error s).trans (right_compare s hf)) (norm_nonneg _)

theorem polar_estimates (hf : X * F = X) :
    IsProj (s.E 0) ∧ s.E 0 * X = X ∧ ‖X*Xᵀ - s.E 0‖ ≤ ‖Xᵀ*X-F‖ ∧
    (∀ (K : Type) [Fintype K] (D : Matrix J K ℝ),
      ‖(X-unitPart s)*D‖^2 ≤ ‖Xᵀ*X-F‖ * ‖D*Dᵀ‖) ∧
    (∀ (K : Type) [Fintype K] (D : Matrix I K ℝ),
      ‖(X-unitPart s)ᵀ*D‖^2 ≤ ‖Xᵀ*X-F‖ * ‖D*Dᵀ‖) :=
  ⟨s.isProj _,range_fixes s,gram_compare s hf,fun _ _ => right_polar s hf,
    fun _ _ => left_polar s hf⟩

end Subthree.Frob.Residual.Retain
