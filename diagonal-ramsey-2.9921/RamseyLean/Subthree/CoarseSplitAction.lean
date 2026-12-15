import Subthree.CoarseSmallAction

/-! Recombine the outputs on the two parts of the scalar input. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
namespace Sections
open Ent (action)
variable {p q : ℕ} {D H a : ℝ} {L : W → V → ℝ} {f g : V → ℝ}

lemma split_output (μ : Weights W) (ν : Weights V) (L : W → V → ℝ)
    (hp : Even p) (f : V → ℝ) :
    out μ ν L p f ≤ (2:ℝ)^p *
      (out μ ν L p (fun v => small (f v)) + (2:ℝ)^p * out μ ν L p (fun v => tail (f v))) := by
  have he (w) : action ν L f w = action ν L (fun v => small (f v)) w +
      2 * action ν L (fun v => tail (f v)) w := by
    unfold action
    rw [← Weights.mean_scale,← Weights.mean_add]
    congr 1
    funext v
    linear_combination L w v * small_tail (f v)
  unfold out
  rw [← Weights.mean_scale,← Weights.mean_add,← Weights.mean_scale]
  apply μ.mean_mono
  intro w
  rw [he]
  apply hp.add_pow_le.trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    (add_nonneg (hp.pow_nonneg _) (mul_nonneg (by positivity) (hp.pow_nonneg _)))

lemma combine_tail (p : ℕ) (hc : 0 ≤ C) (ν : Weights V) (f : V → ℝ) :
    2^p * (C * scale ν p f +
      2^p * (2^(p+1)*C * scale ν p (fun v => tail (f v)))) ≤ 2^(p+1)*C*scale ν p f := by
  have ht := mul_le_mul_of_nonneg_left (scale_tail ν p f) hc
  unfold factor at ht
  rw [pow_succ,Nat.mul_comm 2,pow_mul] at ht
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2^p by positivity)]

end Sections

end Subthree.Frob.Residual.Retain
