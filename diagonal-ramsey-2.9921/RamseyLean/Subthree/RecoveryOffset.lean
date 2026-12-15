import Subthree.RecoveryOverlap

/-! Separate a conditional mean from the two moment blocks in the mixed analysis matrix. -/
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

def offset (μ : Weights W) (x : W → Vec K) := cross μ x (fun _ => entryVec 1)

lemma cross_pair (μ : Weights W) (x : W → Vec K) (y : W → Vec I) (z : W → Vec J) :
    ‖cross μ x (fun w => pairVec (y w) (z w))‖^2 =
      ‖cross μ x y‖^2 + ‖cross μ x z‖^2 := by
  simp only [cross_avg,pair_inner,mul_add,Weights.avg_rows,Weights.mean_add]

omit [Fintype K] [Fintype I] in
lemma cross_scale (μ : Weights W) (x : W → Vec K) (y : W → Vec I) (c : ℝ) :
    cross μ x (fun w => c • y w) = c • cross μ x y := by
  ext k i
  simp only [cross_entry,Matrix.smul_apply,smul_eq_mul,← Weights.mean_scale,
    mul_left_comm c]

omit [Fintype K] [Fintype I] in
lemma cross_center (μ : Weights W) (x : W → Vec K) (y : W → Vec I) (v : Vec I) :
    cross μ x (fun w => y w - v) = cross μ x y - offset μ x * vᵀ := by
  ext k i
  simp only [offset,cross_entry,Matrix.sub_apply,mul_sub,Weights.mean_sub,
    Matrix.mul_apply,transpose_apply,Fintype.sum_unique,entryVec,Tensor.vec,Matrix.of_apply,
    mul_one,Weights.mean_right]

omit [Fintype I] in
lemma lifted_product (u : Vec I) : Quad.lifted u = prodVec u u := by
  ext ⟨i,j⟩
  simp [Quad.lifted,Quad.vectorize,prodVec,box,Tensor.vec,Matrix.mul_apply]

end Subthree.Frob.Residual.Retain
