import Subthree.FeeTests

/-! Quadratic scaling for the logarithmic cost of a normal coordinate. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

def f (x : ℝ) := -x - log (1-x)

variable {x y u : ℝ}

lemma series (hx : 0 ≤ x) (h : x < 1) :
    HasSum (fun n : ℕ => x^(n+2)/((n:ℝ)+2)) (f x) := by
  have q := hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg hx])
  convert (hasSum_nat_add_iff' 1).mpr q using 1
  · ext n
    push_cast
    ring
  · simp [f]
    ring

lemma f_nn (h : x < 1) : 0 ≤ f x := by
  unfold f
  linarith only [log_le_sub_one_of_pos (show 0 < 1-x by linarith)]

lemma f_mono (hx : 0 ≤ x) (he : x ≤ y) (hy : y < 1) : f x ≤ f y := by
  refine hasSum_le (fun n => ?_) (series hx (he.trans_lt hy)) (series (hx.trans he) hy)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx he _) (by positivity)

lemma f_scale (hx : 0 ≤ x) (hy : x < 1) (hu : 0 ≤ u) (hv : u ≤ 1) :
    f (u*x) ≤ u^2 * f x := by
  have ha := (mul_le_of_le_one_left hx hv).trans_lt hy
  refine hasSum_le (fun n => ?_) (series (mul_nonneg hu hx) ha)
    ((series hx hy).mul_left (u^2))
  rw [mul_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hu hv (by omega)) (by positivity)) (by positivity)

end Subthree.Regular
