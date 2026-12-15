import Subthree.RetentionOffDiagonal

/-! The mixed Gram average costs at most the product of one directional bound and the other trace, also after conditioning. -/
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

variable {σ : Weights W} {z : W → Vec J}

lemma mixed_gram (μ : Weights W) (y : W → Vec I) (z : W → Vec J) :
    μ.avg (fun w v => Tensor.kernel y w v * Tensor.kernel z w v) =
      ‖(analysis μ z)ᵀ * analysis μ y‖^2 := by
  simpa only [masked,one_mul,one_smul,mul_comm (Tensor.kernel z _ _)] using
    (masked_cross μ z y (fun _ => 1)).symm

lemma off_bound (y : W → Vec I) (hz : Variance μ z b) (hb : 0 ≤ b) :
    dist (meanVec μ (fun w => two (pairVec (y w) (z w))))
      (meanVec μ (fun w => independent (y w) (z w))) ^ 2 ≤
      2 * (b * μ.mean (fun w => ‖y w‖^2)) := by
  rw [coupled_cost,mixed_gram]
  have hu := Op.transpose (hz.analysis_op hb) (Real.sqrt_nonneg _) (analysis μ y)
  have he := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [mul_pow,Real.sq_sqrt hb,analysis_norm] at he
  exact mul_le_mul_of_nonneg_left he (by norm_num)

lemma dominated_mean (h : Ent.Density σ μ C) (f : W → ℝ) (hf : ∀ w, 0 ≤ f w) :
    σ.mean f ≤ exp C * μ.mean f := by
  rw [Weights.mean,Weights.mean,mul_sum]
  exact sum_le_sum fun w _ =>
    (mul_le_mul_of_nonneg_right (h.bound w) (hf w)).trans_eq (mul_assoc _ _ _)

lemma dominated_variance (h : Ent.Density σ μ C) (hz : Variance μ z b) :
    Variance σ z (exp C * b) := by
  intro v
  apply (dominated_mean h _ (fun _ => sq_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hz v) (exp_pos _).le

end Subthree.Frob.Residual.Retain
