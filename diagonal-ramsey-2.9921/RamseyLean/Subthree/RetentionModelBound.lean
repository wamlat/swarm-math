import Subthree.RetentionModelNorm

/-! Uniform bounds for the reference tensors hold on all graph cells independently of the conditional mass. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)
variable [DecidableEq W] [DecidableEq I] [DecidableEq J]
variable {m k l : ℕ} {D : Split μ A}
namespace Coordinates
variable (U : Coordinates D y z m δ)

lemma normalized_size {M : Matrix I I ℝ} (hn : 0 < n) (h : ‖M‖^2 ≤ b*n^2) :
    ‖n⁻¹ • M‖^2 ≤ b := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n^2)⁻¹)).trans_eq (by field_simp)

lemma model_size (hy : ∀ w, ‖y w‖^2 ≤ b*√(m:ℝ)) (hz : ∀ w, ‖z w‖^2 ≤ C*(m:ℝ)) (a : A) :
    ‖U.modelCov a‖ ≤ √(b/δ + C/δ) := by
  apply Real.le_sqrt_of_sq_le
  rw [modelCov,pair_tensor_sq,diagonal_sq]
  have hp := Real.sqrt_pos.mpr U.size
  exact add_le_add (normalized_size (M := U.p a) hp (retained_mass (U.quad a) hp U.threshold hy))
    (normalized_size (M := U.q a) U.size (retained_mass (U.lin a) U.size U.threshold hz))

lemma moment_size (B : Type) [Fintype B] [DecidableEq B] (hy : ∀ w, ‖y w‖^2 ≤ b*√(m:ℝ))
    (hz : ∀ w, ‖z w‖^2 ≤ C*(m:ℝ)) (a : A) :
    ‖U.modelMoment B a‖ ≤ gaussianSize B (√(b/δ + C/δ)) :=
  gaussian_norm B (U.model_size hy hz a)


end Coordinates

end Subthree.Frob.Residual.Retain
