import Subthree.RunPackedStable

/-! The normalized graph kernel and the column mean term use the same factor of the original graph scale. -/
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
open Pivot (column column_analysis)

lemma scaled_analysis (ρ : Weights W) (ν : Weights V) (T : W → V → ℝ) (hr : 0 < r) :
    analysis ρ (Residual.raw ν T r) = √r • encode ρ ν (fun w v => T w v / r) := by
  ext w v
  simp only [analysis,rows,Residual.raw,Tensor.vec,encode,Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hr.le]

lemma scaled_covariance (ρ : Weights W) (ν : Weights V) (T : W → V → ℝ) (hr : 0 < r) :
    r * ‖encode ρ ν (fun w v => T w v / r) *
      (encode ρ ν (fun w v => T w v / r))ᵀ‖ =
    ‖encode ρ ρ (kernel (Residual.raw ν T r))‖ := by
  rw [← analysis_left,scaled_analysis ρ ν T hr,transpose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Real.mul_self_sqrt hr.le,norm_smul,Real.norm_of_nonneg hr.le]

lemma scaled_offset (ρ : Weights W) (ν : Weights V) (T : W → V → ℝ) (hr : 0 < r) :
    r * ν.mean (fun v => (ρ.mean fun w => T w v / r)^2) =
    ‖offset ρ (Residual.raw ν T r)‖^2 := by
  rw [squares,Weights.mean,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [offset,cross_entry]
  simp only [Residual.raw,Tensor.vec,Matrix.of_apply,entryVec,mul_one,div_eq_mul_inv,
    Weights.mean_right,Weights.mean_scale]
  field_simp
  rw [Real.sq_sqrt hr.le,Real.sq_sqrt (ν.nonneg _)]
  ring

end Subthree.Frob.Residual.Retain
