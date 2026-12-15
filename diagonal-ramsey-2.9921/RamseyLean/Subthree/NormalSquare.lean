import Subthree.EllipsoidCut
import Subthree.NormalQuantile

/-! Relate standard normal probabilities to the gamma law of
shape one half. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Normal
open Ellipsoid

lemma step_int (z : ℝ) : Integrable (step z) (gaussianReal 0 1) := by
  refine Integrable.of_bound (Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const measurable_const).aestronglyMeasurable 1 ?_
  filter_upwards with x
  exact (abs_of_nonneg (step_range z x).1).le.trans (step_range z x).2

lemma step_meas (z : ℝ) : Measurable (step z) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

lemma prob (z : ℝ) : (∫ x, step z x ∂gaussianReal 0 1) = C z := by
  rw [C,cdf_eq_real,← integral_indicator_one measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ≤ z <;> simp [step,h]

lemma reflect (z : ℝ) : (∫ x, step z (-x) ∂gaussianReal 0 1) = C z := by
  rw [← integral_map (show Measurable (fun x : ℝ => -x) by fun_prop).aemeasurable
    (step_meas z).aestronglyMeasurable,gaussianReal_map_neg,neg_zero,prob]

lemma neg_int (z : ℝ) : Integrable (fun x => step z (-x)) (gaussianReal 0 1) := by
  apply Integrable.comp_measurable (g := step z) _ (show Measurable (fun x : ℝ => -x) by fun_prop)
  rw [gaussianReal_map_neg,neg_zero]
  exact step_int _

theorem reflect_cdf (z : ℝ) : C (-z) = 1-C z := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h : ∀ᵐ x ∂gaussianReal 0 1, x ≠ z := by rw [ae_iff]; simp
  rw [← reflect (-z),← prob z,← show (∫ _, (1:ℝ) ∂gaussianReal 0 1) = 1 by simp,
    ← integral_sub (integrable_const _) (step_int _)]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rcases hx.lt_or_gt with h|h
  · simp [step,h.le,h.not_ge]
  simp [step,h.le,h.not_ge]

lemma half_law : (gaussianReal 0 1).map (fun x => x^2/2) = gammaMeasure (1/2) 1 := by
  let G := Frame.standardFrame 1
  have h := G.radius_law {0} (by simp)
  have hr : (fun x : ℝ => x^2/2) ∘ G.W 0 = G.radius {0} := by
    ext; simp [Frame.radius]
  rw [← G.standard 0,Measure.map_map (by fun_prop) (G.measW _),hr,h]
  simp

lemma gamma_step {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) :
    (∫ u, step y u ∂gammaMeasure s 1) = GammaLaw.cdf s y := by
  rw [GammaLaw.weighted hs]
  have he (u : ℝ) : GammaLaw.weight s u / Gamma s * step y u =
      (Iic y).indicator (fun t => GammaLaw.weight s t / Gamma s) u := by
    by_cases h : u ≤ y <;> simp [step,h]
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Iic,GammaLaw.cdf,intervalIntegral.integral_of_le hy,
    integral_div]
  rfl

theorem square {z : ℝ} (hz : 0 ≤ z) :
    GammaLaw.cdf (1/2) (z^2/2) = 2*C z-1 := by
  rw [← gamma_step (by norm_num) (by positivity),← half_law,
    integral_map (by fun_prop) (step_meas _).aestronglyMeasurable]
  have he (x : ℝ) : step (z^2/2) (x^2/2) = step z x + step z (-x) - 1 := by
    have h : x^2/2 ≤ z^2/2 ↔ x ≤ z ∧ -x ≤ z := by
      rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2),sq_le_sq,abs_of_nonneg hz,
        abs_le]
      constructor <;> intro h <;> constructor <;> linarith
    simp only [step,h]
    by_cases a : x ≤ z <;> by_cases b : -x ≤ z <;> simp [a,b]
    linarith
  simp_rw [he]
  have hi : Integrable (fun x => step z x + step z (-x)) (gaussianReal 0 1) :=
    (step_int z).add (neg_int z)
  rw [integral_sub hi (integrable_const _),
    integral_add (step_int z) (neg_int z),prob,reflect,integral_const,probReal_univ,one_smul]
  ring

end Normal
end Subthree.Regular
