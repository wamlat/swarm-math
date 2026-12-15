import Subthree.CoarseSignal

/-! A comparison of coefficients on two cells costs at most their squared difference in tensor means. -/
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
variable {ρ σ : Weights W} {B : W → V → ℝ}

lemma signal_distance (ρ σ : Weights W) (ν : Weights V) (x : W → Vec K)
    (B : W → V → ℝ) (hn : 0 < n) (hr : n ≤ r) :
    ν.mean (fun v => ‖signal ρ x (fun w a => B w a / r) n v -
      signal σ x (fun w a => B w a / r) n v‖^2) ≤
      ‖meanVec ρ (productRows x (Residual.raw ν B r)) -
        meanVec σ (productRows x (Residual.raw ν B r))‖^2 := by
  have h := hn.trans_le hr
  simp only [Weights.mean,squares,Matrix.sub_apply,mul_sum,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro v _
  rw [← Real.sq_sqrt (ν.nonneg v),← mul_pow,mul_sub,
    signal_raw ρ ν x B n h,signal_raw σ ν x B n h,← mul_sub,mul_pow,
    div_pow,Real.sq_sqrt hn.le,Real.sq_sqrt h.le]
  exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one h).mpr hr)

end Subthree.Frob.Residual.Retain
