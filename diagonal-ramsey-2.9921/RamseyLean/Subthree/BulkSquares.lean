import Subthree.BulkSmooth

/-! Separate the error of the projection from the error of approximating the square by a bounded wave. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

lemma diff_square {x y : ℝ} (hr : 0 < r) :
    |smooth r x ^ 2 - smooth r y ^ 2| ≤ |x-y| * (|x|+|y|) := by
  rw [sq_sub_sq,abs_mul,mul_comm]
  exact mul_le_mul (smooth_close hr) ((abs_add_le _ _).trans
    (add_le_add (smooth_abs _ hr) (smooth_abs _ hr))) (abs_nonneg _) (abs_nonneg _)

lemma smooth_square {x : ℝ} (ht : 0 < t) (hk : 0 ≤ K) (hx : x^2 ≤ K*t) :
    |x^2 - smooth (2*√t) x ^ 2| ≤ K*x^2 := by
  have hr : 0 < 2*√t := by positivity
  have hx' : x^2/(2*√t)^2 ≤ K/4 := by
    rw [div_le_iff₀ (by positivity),mul_pow,Real.sq_sqrt ht.le]
    exact hx.trans_eq (by ring)
  rw [sq_sub_sq,abs_mul,mul_comm]
  apply (mul_le_mul (smooth_error x hr) ((abs_add_le x _).trans
    (add_le_add le_rfl (smooth_abs x hr))) (abs_nonneg _) (by positivity)).trans
  calc
    _ ≤ (K/4 * |x|) * (|x|+|x|) := by gcongr
    _ = K/2*x^2 := by rw [← sq_abs x]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (half_le_self hk) (sq_nonneg _)

lemma smooth_crude (x : ℝ) (ht : 0 < t) :
    |x^2 - smooth (2*√t) x ^ 2| ≤ x^2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (sq_le_sq.mpr (smooth_abs _ (by positivity))))]
  exact sub_le_self _ (sq_nonneg _)


end Bulk

end Subthree
