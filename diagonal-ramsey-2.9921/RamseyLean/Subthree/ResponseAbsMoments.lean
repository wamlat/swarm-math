import Subthree.RunQuadSupport

/-! Power bounds for every absolute pair moment, including odd orders. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

lemma abs_power_four (x : ℝ) (p : ℕ) : |x|^p ≤ 1 + x^(4*p) := by
  rw [mul_comm 4,pow_mul,← abs_pow,← Even.pow_abs (show Even 4 by decide)]
  generalize |x^p| = z
  nlinarith [sq_nonneg (z-1),sq_nonneg (z^2-1)]

lemma abs_pair {x : V → Vec I} {p : ℕ} (hn : 0 ≤ n) (h : pairMoment ν n x p ≤ b) :
    n^p * ν.avg (fun v w => |⟪x v,x w⟫|^p) ≤ 1+b := by
  have hu := ν.mean_mono fun v => ν.mean_mono fun w => abs_power_four (n*⟪x v,x w⟫) p
  simp only [abs_mul,abs_of_nonneg hn,mul_pow,Weights.mean_scale,Weights.mean_add,
    Weights.mean_const] at hu
  rw [Weights.avg_rows]
  unfold pairMoment at h
  simpa only [mul_pow] using hu.trans (add_le_add le_rfl (by simpa only [mul_pow,
    Weights.mean_scale] using h))

end Subthree.Frob.Residual.Retain
