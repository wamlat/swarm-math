import Subthree.RecoveryOffset

/-! Bound the cost of centering the squares by the squared conditional mean of the test vectors. -/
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

lemma cross_feature (μ : Weights W) (x : W → Vec K) (y : W → Vec I) (z : W → Vec J)
    (P : Matrix I I ℝ) (hn : 0 < n) :
    ‖cross μ x (fun w => feature n P (y w) (z w))‖^2 ≤
      (1+‖P‖^2) * ‖offset μ x‖^2 + n * (‖cross μ x z‖^2 +
        ‖cross μ x (productRows y y)‖^2) := by
  simp only [feature,cross_pair,cross_scale,lifted_product,cross_center,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,Real.sq_sqrt hn.le,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have he := sq_error_matrix
    (√n • cross μ x (productRows y y)) (offset μ x * (Quad.vectorize P)ᵀ)
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt hn.le,bias_product] at he
  unfold offset Localize.productRows at *
  linarith only [he]

end Subthree.Frob.Residual.Retain
