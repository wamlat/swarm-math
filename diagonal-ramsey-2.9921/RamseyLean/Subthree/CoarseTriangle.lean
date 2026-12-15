import Subthree.RunPolarCost

/-! Two mean square errors bound the cost of comparing the outer endpoints. -/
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

lemma mean_step (ν : Weights V) (x y z : V → Vec K) :
    ν.mean (fun v => ‖x v-z v‖^2) ≤
      2 * ν.mean (fun v => ‖x v-y v‖^2) + 2 * ν.mean (fun v => ‖z v-y v‖^2) := by
  rw [← Weights.mean_scale,← Weights.mean_scale,← Weights.mean_add]
  apply ν.mean_mono
  intro v
  simpa only [sub_sub_sub_cancel_right] using sq_error_matrix (x v-y v) (z v-y v)

end Subthree.Frob.Residual.Retain
