import Subthree.RecoveryChargeBound

/-! The global variance bound converts the averaged pairing to the desired squared projection norm. -/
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

lemma projected_overlap {Q : Matrix W W ℝ} (hq : IsProj Q)
    (hn : 0 < n) (hb : 0 < b) (hv : Variance μ x (b/n)) :
    ‖encode μ μ (kernel x) * Q‖^2 ≤ b * (⟪encode μ μ (kernel x),Q⟫ / n) := by
  rw [projection_cross _ _ hq,← analysis_left,Matrix.mul_assoc,← hq.symm,
    ← Matrix.transpose_mul]
  apply (pow_le_pow_left₀ (norm_nonneg _) (hv.analysis_op (by positivity) _) 2).trans_eq
  rw [mul_pow,Matrix.frobenius_norm_transpose,Real.sq_sqrt (by positivity),
    hq.symm]
  ring

end Subthree.Frob.Residual.Retain
