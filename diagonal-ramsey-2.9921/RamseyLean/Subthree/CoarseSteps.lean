import Subthree.CoarseBall

/-! Estimate the total error by the change of level, centering and polar substitution. -/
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

lemma steps_three (x y z w : Vec K) :
    ‖x-w‖^2 ≤ 4*‖x-y‖^2 + 4*‖y-z‖^2 + 4*‖z-w‖^2 := by
  have he := sq_error_matrix (x-y) (z-y)
  rw [sub_sub_sub_cancel_right,norm_sub_rev z y] at he
  have hf := sq_error_matrix (x-z) (w-z)
  rw [sub_sub_sub_cancel_right,norm_sub_rev w z] at hf
  linarith only [he,hf,sq_nonneg ‖z-w‖]

lemma mean_steps (ν : Weights V) (x y z w : V → Vec K) (hw : ∀ v, ‖w v‖ ≤ C) :
    ν.mean (fun v => ‖shrink C (x v) • x v - w v‖^2) ≤
      4 * ν.mean (fun v => ‖x v-y v‖^2) +
      4 * ν.mean (fun v => ‖y v-z v‖^2) +
      4 * ν.mean (fun v => ‖z v-w v‖^2) := by
  apply (ν.mean_mono (fun v =>
    (shrink_close (x v) (w v) (hw v)).trans (steps_three _ (y v) (z v) _))).trans_eq
  rw [Weights.mean_add,Weights.mean_add,Weights.mean_scale,Weights.mean_scale,Weights.mean_scale]

end Subthree.Frob.Residual.Retain
