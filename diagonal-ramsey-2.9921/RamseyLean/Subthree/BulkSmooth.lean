import Subthree.BulkWeighted

/-! Write the cosine deficit as the square of a Lipschitz approximation to the identity. -/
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

def smooth (r x : ℝ) := r * sin (x / r)

lemma smooth_close {x y : ℝ} (hr : 0 < r) : |smooth r x - smooth r y| ≤ |x-y| := by
  rw [smooth,smooth,← mul_sub,abs_mul,abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) hr.le).trans_eq
  rw [← sub_div,abs_div,abs_of_pos hr,mul_div_cancel₀ _ hr.ne']

lemma smooth_abs (x : ℝ) (hr : 0 < r) : |smooth r x| ≤ |x| := by
  have h := smooth_close (x := x) (y := 0) hr
  simpa only [show smooth r 0 = 0 by simp [smooth], sub_zero] using h

lemma smooth_error (x : ℝ) (hr : 0 < r) : |x-smooth r x| ≤ x^2/r^2 * |x| := by
  have e : x - smooth r x = r*(x/r - sin (x/r)) := by
    rw [smooth,mul_sub,mul_div_cancel₀ _ hr.ne']
  rw [e,abs_mul,abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le _) hr.le).trans
  rw [abs_div,abs_of_pos hr,div_pow,pow_succ,sq_abs]
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg x) (abs_nonneg x)]

lemma smooth_sq (x : ℝ) (ht : 0 < t) :
    smooth (2*√t) x ^ 2 = 2*t*(1-cos (x/√t)) := by
  rw [smooth,mul_pow,Real.sin_sq_eq_half_sub,mul_pow,Real.sq_sqrt ht.le,
    show 2*(x/(2*√t)) = x/√t by ring]
  ring


end Bulk

end Subthree
