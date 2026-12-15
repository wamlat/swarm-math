import Mathlib.Probability.Distributions.Gamma
import Subthree.GammaLaw

/-! Integral identities for the rate-one gamma law. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

open ProbabilityTheory
namespace GammaLaw
variable {s : ℝ}

lemma positive_support (s : ℝ) : ∀ᵐ x ∂gammaMeasure s 1, 0 ≤ x := by
  apply (ae_withDensity_iff (measurable_gammaPDFReal s 1).ennreal_ofReal).mpr
  filter_upwards with x hx
  exact le_of_not_gt (fun he => hx (gammaPDF_of_neg he))

lemma weighted (hs : 0 < s) (g : ℝ → ℝ) :
    (∫ x, g x ∂gammaMeasure s 1) =
      ∫ x in Ioi (0:ℝ), (weight s x / Gamma s) * g x := by
  unfold gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_gammaPDFReal s 1).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hs zero_lt_one _),smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0) (by
    intro x hx
    simp [gammaPDFReal,show ¬ 0 ≤ x from hx]),integral_Ici_eq_integral_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [weight,gammaPDFReal,(mem_Ioi.mp hx).le,↓reduceIte,one_rpow,one_mul]
  ring

theorem laplace (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, exp (-t*x) ∂gammaMeasure s 1) = (1 / (1+t)) ^ s := by
  rw [weighted hs]
  have he (x : ℝ) : weight s x / Gamma s * exp (-t*x) =
      (x ^ (s-1) * exp (-((1+t)*x))) / Gamma s := by
    unfold weight
    rw [show -((1+t)*x) = -x + -t*x by ring,exp_add]
    ring
  simp_rw [he]
  rw [integral_div,integral_rpow_mul_exp_neg_mul_Ioi hs (by linarith),
    mul_div_cancel_right₀ _ (Gamma_pos_of_pos hs).ne']

theorem partial_first (hs : 0 < s) {y : ℝ} (hy : 0 < y) :
    (∫ x, max (y - x) 0 ∂gammaMeasure s 1) =
      y * cdf s y - s * (cdf s y - flux s y) := by
  rw [weighted hs]
  let f := fun x => weight s x / Gamma s * (y-x)
  have ir : (∫ x in Ioi (0:ℝ), weight s x / Gamma s * max (y-x) 0) =
      ∫ x in (0:ℝ)..y, f x := by
    have he (x : ℝ) : weight s x / Gamma s * max (y-x) 0 = (Iic y).indicator f x := by
      by_cases h : x ≤ y
      · rw [indicator_of_mem (mem_Iic.mpr h),max_eq_left (sub_nonneg.mpr h)]
      · rw [indicator_of_notMem (mem_Iic.mp.mt h),max_eq_right (by linarith),mul_zero]
    simp_rw [he]
    rw [setIntegral_indicator measurableSet_Iic,intervalIntegral.integral_of_le hy.le]
    rfl
  rw [ir]
  let F := fun x => y * cdf s x - s * (cdf s x - flux s x)
  have hc : ContinuousOn F (Icc 0 y) := by
    have hh := (cont hs).mono (show Icc 0 y ⊆ Ici 0 from Icc_subset_Ici_self)
    exact (hh.const_mul _).sub ((hh.sub (flux_cont hs).continuousOn).const_mul _)
  have hd : ∀ x ∈ Ioo 0 y, HasDerivAt F (f x) x := by
    intro x hx
    have h := derivative hs hx.1
    convert (h.const_mul y).sub ((h.sub (flux_derivative hs hx.1)).const_mul s) using 1
    dsimp only [f]
    field_simp
    ring
  have hi : IntervalIntegrable f volume 0 y :=
    ((local_int hs hy.le).div_const _).mul_continuousOn (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.le hc hd hi]
  simp only [F,zero,flux_zero hs,mul_zero,sub_zero]

end GammaLaw
end Subthree.Regular
