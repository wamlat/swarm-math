import Subthree.LaplaceTilt

/-! The same strict inequality rules out an undesired sign pattern
and three distinct zeros. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Turns

namespace Good
variable {f : ℝ → ℝ} {b x y z : ℝ} (h : Good f b)
include h

lemma secant (a : ℝ) (hxy : x < y) (hy : y < b) :
    ∃ u ∈ Ioo x y, exp (-a*u) * L (adjust f a) u =
      (scaled f a y - scaled f a x)/(y-x) :=
  exists_hasDerivAt_eq_slope (scaled f a) (fun u => exp (-a*u) * L (adjust f a) u)
    hxy (fun _ ht => (h.derivative a (ht.2.trans_lt hy)).continuousAt.continuousWithinAt)
    (fun _ ht => h.derivative a (ht.2.trans hy))

theorem no_three (hxy : x < y) (hyz : y < z) (hz : z < b)
    (hx₀ : L f x ≤ 0) (hy₀ : 0 ≤ L f y) (hz₀ : L f z ≤ 0) : False := by
  obtain ⟨a,ha⟩ := tilt h.signs
  have h₁ : scaled f a x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hx₀
  have h₂ : 0 ≤ scaled f a y := mul_nonneg (exp_pos _).le hy₀
  have h₃ : scaled f a z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hz₀
  obtain ⟨u,hu,he⟩ := h.secant a hxy (hyz.trans hz)
  obtain ⟨v,hv,hk⟩ := h.secant a hyz hz
  have hp : 0 ≤ L (adjust f a) u := by
    apply nonneg_of_mul_nonneg_right _ (exp_pos (-a*u))
    rw [he]
    exact div_nonneg (sub_nonneg.mpr (h₁.trans h₂)) (sub_nonneg.mpr hxy.le)
  have hm : L (adjust f a) v ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (exp_pos (-a*v))
    rw [hk]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h₃.trans h₂)) (sub_nonneg.mpr hyz.le)
  exact hm.not_gt (strict_lift (adjust_ne h.nonzero a)
    (h.adjusted a (hu.2.trans (hyz.trans hz))) (h.adjusted a (hv.2.trans hz))
    (hu.2.trans hv.1) hp ha)

theorem order : SignOrder (L f) (Iio b) :=
  fun _ _ _ _ _ hz he hk hx₀ hy₀ hz₀ => h.no_three he hk hz hx₀.le hy₀.le hz₀.le

theorem zeros : FewZeros (L f) (Iio b) :=
  fun _ _ _ _ _ hz he hk hx₀ hy₀ hz₀ => h.no_three he hk hz hx₀.le hy₀.ge hz₀.le

theorem descent (hxy : x < y) (hy : y < b) (hx₀ : 0 < L f x)
    (hy₀ : L f y < 0) : Falls f := by
  by_contra hn
  exact hy₀.not_ge (strict_lift h.nonzero (h.finite _ (hxy.trans hy)) (h.finite _ hy)
    hxy hx₀.le hn).le

end Good

end Turns

end Subthree.Marginal.Extreme
