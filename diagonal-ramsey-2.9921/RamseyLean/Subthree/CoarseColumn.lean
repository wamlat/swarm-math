import Subthree.RunCoarseLimit

/-! Relate a column response to the transpose of the cell analysis matrix. -/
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

omit [Fintype K] [Fintype V] in
lemma column_response (ρ : Weights W) (x : W → Vec K) (B : W → V → ℝ) (v : V) :
    response ρ x B v = (analysis ρ x)ᵀ * column ρ B v := by
  ext k
  rw [response_entry,Matrix.mul_apply,Weights.mean]
  apply sum_congr rfl
  intro w _
  simp only [analysis,rows,Matrix.of_apply,transpose_apply,column,Tensor.vec]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (ρ.nonneg _),mul_comm (x w k ())]

lemma column_error (ρ : Weights W) (ν : Weights V) (B : W → V → ℝ)
    (M : Matrix K W ℝ) :
    ν.mean (fun v => ‖M * column ρ B v‖^2) = ‖M * encode ρ ν B‖^2 := by
  rw [← analysis_norm,analysis_map,column_analysis,← Matrix.transpose_mul,
    Matrix.frobenius_norm_transpose]

omit [Fintype V] [Fintype K] in
lemma column_signal (ρ : Weights W) (x : W → Vec K) (B : W → V → ℝ) (v : V) :
    signal ρ x B n v = √n • ((analysis ρ x)ᵀ * column ρ B v) := by
  rw [signal,column_response]

end Subthree.Frob.Residual.Retain
