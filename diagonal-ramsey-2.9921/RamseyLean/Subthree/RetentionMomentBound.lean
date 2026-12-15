import Subthree.RetentionCoefficient

/-! Signed column averages of coefficient tensors have small squared norm uniformly over the column multiplier. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

lemma moment_pairing {f : V → ℝ} (hf : ∀ v, |f v| ≤ 1) (ν : Weights V) (z : V → Vec I) :
    ‖moment ν z f‖^2 ≤ pairingNorm ν z := by
  apply (moment_bound ν z f hf).trans
  rw [one_pow,one_mul,Weights.avg_rows]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [encode_norm,Mixed.err]
  apply (Mixed.sq_mean _ _).trans
  apply ν.mean_mono
  intro v
  simpa only [Tensor.kernel,sq_abs] using Mixed.sq_mean ν (fun w => |Tensor.kernel z v w|)

lemma coefficient_moment {p q : ℕ} {x : V → Vec I} {y : V → Vec J} {f : V → ℝ}
    (hf : ∀ v, |f v| ≤ 1) (hn : 0 < n) (hc : 0 ≤ C)
    (hx : pairMoment ν n x p ≤ C^2) (hy : pairMoment ν n y q ≤ C^2) :
    ‖moment ν (fun v => coefficient p q (x v) (y v)) f‖^2 ≤ C/n^(p+q) :=
  (moment_pairing hf ν _).trans (coefficient_bound hn hc hx hy)

lemma average_test (ν : Weights V) (z : V → Vec I) (w : Vec I) :
    ν.mean (fun v => |⟪w,z v⟫|) ≤ ‖w‖ * √(pairingNorm ν z) := by
  let f : V → ℝ := fun v => if 0 ≤ ⟪w,z v⟫ then 1 else -1
  have hf (v) : |f v| ≤ 1 := by unfold f; split <;> norm_num
  have he (v) : |⟪w,z v⟫| = f v * ⟪w,z v⟫ := by
    unfold f
    split
    · next h => rw [abs_of_nonneg h,one_mul]
    · next h => rw [abs_of_neg (not_le.mp h),neg_one_mul]
  simp only [he,← moment_test]
  exact (inner_le _ _).trans (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (moment_pairing hf ν z)) (norm_nonneg _))

end Subthree.Frob.Residual.Retain
