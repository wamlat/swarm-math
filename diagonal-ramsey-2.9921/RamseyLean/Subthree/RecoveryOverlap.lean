import Subthree.RecoveryPolarLimit

/-! Conditional cross moments and inner products of kernels in a common cell. -/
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

def cross (μ : Weights W) (x : W → Vec K) (y : W → Vec I) :=
  (analysis μ x)ᵀ * analysis μ y

omit [Fintype K] [Fintype I] in
lemma cross_entry (μ : Weights W) (x : W → Vec K) (y : W → Vec I) (k : K) (i : I) :
    cross μ x y k i = μ.mean fun w => x w k () * y w i () := by
  simp only [cross,analysis,rows,Matrix.mul_apply,transpose_apply,Matrix.of_apply,Weights.mean,
    mul_mul_mul_comm (√_) _ (√_), Real.mul_self_sqrt (μ.nonneg _)]

lemma cross_kernel (μ : Weights W) (x : W → Vec K) (y : W → Vec I) :
    ⟪encode μ μ (kernel x),encode μ μ (kernel y)⟫ = ‖cross μ x y‖^2 := by
  rw [← analysis_left,← analysis_left,move_left,← Matrix.mul_assoc,← move_right]
  exact real_inner_self_eq_norm_sq _

lemma cross_avg (μ : Weights W) (x : W → Vec K) (y : W → Vec I) :
    ‖cross μ x y‖^2 = μ.avg fun v w => ⟪x v,x w⟫ * ⟪y v,y w⟫ := by
  rw [← cross_kernel,encode_inner,Weights.avg_rows]
  rfl

lemma cross_map {M : Matrix J I ℝ} (hb : 0 ≤ b) (ho : Op M b) (μ : Weights W)
    (x : W → Vec K) (y : W → Vec I) :
    ‖cross μ x (fun w => M*y w)‖^2 ≤ b^2 * ‖cross μ x y‖^2 := by
  rw [cross,cross,analysis_map,← Matrix.mul_assoc,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Op.right (Op.transpose ho hb) hb _) _

end Subthree.Frob.Residual.Retain
