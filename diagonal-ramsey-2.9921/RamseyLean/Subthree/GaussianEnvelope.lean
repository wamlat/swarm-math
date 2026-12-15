import Subthree.CumulantAverage

/-! Growth estimates for complex translates under Gaussian damping. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open Turns


lemma line_bound {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (u : ℝ) :
    ‖line s u‖ ≤ 1 + |u| := by
  have h := base_range hs
  unfold line
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg h.1,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2.le)]
  exact add_le_add h.2.le (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hs.1))

lemma line_power {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (u : ℝ) (j : ℕ) :
    ‖line s u‖^j ≤ 2^j * (1 + |u|^j) := by
  rcases le_total |u| 1 with h|h
  · apply (pow_le_pow_left₀ (norm_nonneg _) ((line_bound hs u).trans
      (show 1+|u| ≤ 2 by linarith)) j).trans
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have he : ‖line s u‖ ≤ 2*|u| := (line_bound hs u).trans (by linarith)
  apply (pow_le_pow_left₀ (norm_nonneg _) he j).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

lemma integrable_gauss {δ : ℝ} (hd : 0 < δ) (j : ℕ) :
    Integrable (fun u : ℝ => (1+|u|^j)*exp (-δ*u^2)) := by
  have he : Integrable (fun u : ℝ => u^j*exp (-δ*u^2)) := by
    simpa only [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq hd (s := j) (by linarith [(Nat.cast_nonneg (α := ℝ) j)]))
  have ha : Integrable (fun u : ℝ => |u|^j*exp (-δ*u^2)) := by
    simpa only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (exp_pos _)] using he.norm
  simp only [add_mul,one_mul]
  exact (integrable_exp_neg_mul_sq hd).add ha

lemma shift_bound {s D R : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hd : 0 < D)
    {z : ℂ} (hz : ‖z‖ ≤ R) (u : ℝ) :
    -D*u^2 + (line s u * z).re ≤ R + R^2/(2*D) + -(D/2)*u^2 := by
  have hr := (norm_nonneg _).trans hz
  have hb := ((le_abs_self _).trans (Complex.abs_re_le_norm (line s u*z))).trans
    ((norm_mul _ _).le.trans (mul_le_mul (line_bound hs u) hz (norm_nonneg _)
      (by positivity)))
  have hv : |u| * R ≤ R^2/(2*D) + (D/2)*u^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity : 0 < 2*D)]
    nlinarith only [sq_nonneg (D*|u|-R),congrArg (fun t => D^2*t) (sq_abs u)]
  linarith only [hb,hv]

end Kernel

end Subthree.Marginal.Extreme
