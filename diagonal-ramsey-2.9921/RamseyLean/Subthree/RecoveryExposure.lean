import Subthree.RecoveryMonomials

/-! The count error is controlled by three raw conditional pairings independent of the spectral bases. -/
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
variable {x : W → Vec K}
open Localize (prodVec productRows kron_product)

def exposure (μ : Weights W) (x : W → Vec K) (y : W → Vec I) (z : W → Vec J) (b δ : ℝ) :=
  (1+b/δ) * ‖offset μ x‖^2 + ((1/δ) * ‖cross μ x z‖^2 +
    (1/δ)^2 * ‖cross μ x (productRows y y)‖^2)

lemma exposure_scale (hn : 1 ≤ n) (hp : ‖P‖^2 ≤ b*n) (x : ℝ) :
    (1+‖P‖^2)*x^2 ≤ n * ((1+b)*x^2) := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hn,hp]) (sq_nonneg _)

lemma projection_cross (μ : Weights W) (x : W → Vec K) {M : Matrix W W ℝ} (hp : IsProj M) :
    ⟪encode μ μ (kernel x),M⟫ = ‖M * analysis μ x‖^2 := by
  rw [← analysis_left,move_right,transpose_transpose,← real_inner_self_eq_norm_sq,
    move_left M,← Matrix.mul_assoc,hp.symm,hp.square]

end Subthree.Frob.Residual.Retain
