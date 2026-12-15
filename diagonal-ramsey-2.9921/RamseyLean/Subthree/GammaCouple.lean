import Subthree.QuantileLimit
import Subthree.GammaPartial

/-! Transform one standard normal into the gamma half-radius
by increasing gamma quantile and decreasing normal input. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

open ProbabilityTheory

lemma Normal.z_measurable : Measurable Normal.z := by
  classical
  have hc : ContinuousOn Normal.z (Ioo 0 1) := fun _ hp =>
    (Normal.continuous hp).continuousWithinAt
  have he : Normal.z = (Ioo (0:ℝ) 1).piecewise Normal.z (fun _ => 0) := by
    ext x
    by_cases h : x ∈ Ioo (0:ℝ) 1
    · rw [piecewise_eq_of_mem _ _ _ h]
    · simp [Normal.z,h,piecewise]
  exact he.symm ▸ hc.measurable_piecewise continuousOn_const measurableSet_Ioo

lemma Normal.z_left (x : ℝ) : Normal.z (Normal.C x) = x :=
  Normal.strict.injective (Normal.inv (Normal.mass x))

lemma Normal.measurable_C : Measurable Normal.C := Normal.strict.monotone.measurable

namespace GammaLaw
variable {s : ℝ}

lemma cumulative (hs : 0 < s) (y : ℝ) :
    (gammaMeasure s 1).real (Iic y) = if 0 < y then cdf s y else 0 := by
  rw [← integral_indicator_one measurableSet_Iic,weighted hs]
  have he (x : ℝ) : weight s x / Gamma s * (Iic y).indicator (1 : ℝ → ℝ) x =
      (Iic y).indicator (fun t => weight s t / Gamma s) x := by
    by_cases h : x ≤ y <;> simp [indicator,h]
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Iic]
  change (∫ x in Ioc (0:ℝ) y, weight s x / Gamma s) = _
  split_ifs with hy
  · rw [integral_div,cdf,intervalIntegral.integral_of_le hy.le]
  rw [Ioc_eq_empty hy,setIntegral_empty]

def fromNormal (hs : 0 < s) (x : ℝ) := (distribution hs).y (Normal.C (-x))
def toNormal (s : ℝ) (r : ℝ) := -Normal.z (cdf s (max r 0))

lemma from_pos (hs : 0 < s) (x : ℝ) : 0 < fromNormal hs x :=
  ((distribution hs).inv (Normal.mass (-x))).1

lemma from_measurable (hs : 0 < s) : Measurable (fromNormal hs) := by
  apply Continuous.measurable
  rw [continuous_iff_continuousAt]
  intro x
  exact (((distribution hs).continuous (Normal.mass (-x))).comp
    (Normal.dc (-x)).continuousAt).comp continuousAt_id.neg

lemma cdf_measurable (hs : 0 < s) : Measurable (fun r => cdf s (max r 0)) := by
  apply Continuous.measurable
  exact (cont hs).comp_continuous (by fun_prop) (fun x => mem_Ici.mpr (le_max_right x 0))

lemma to_measurable (hs : 0 < s) : Measurable (toNormal s) :=
  (Normal.z_measurable.comp (cdf_measurable hs)).neg

lemma recover (hs : 0 < s) (x : ℝ) : toNormal s (fromNormal hs x) = x := by
  have he : cdf s (fromNormal hs x) = Normal.C (-x) :=
    ((distribution hs).inv (Normal.mass (-x))).2
  rw [toNormal,max_eq_left (from_pos hs x).le,he,Normal.z_left,neg_neg]

theorem forward (hs : 0 < s) :
    (gaussianReal 0 1).map (fromNormal hs) = gammaMeasure s 1 := by
  have hn : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg,neg_zero]
  have hm := from_measurable hs
  have : IsProbabilityMeasure ((gaussianReal 0 1).map (fromNormal hs)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (gammaMeasure s 1) := isProbabilityMeasure_gammaMeasure hs zero_lt_one
  apply Measure.ext_of_Iic
  intro y
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  change ((gaussianReal 0 1).map (fromNormal hs)).real (Iic y) = (gammaMeasure s 1).real (Iic y)
  rw [cumulative hs,measureReal_def,Measure.map_apply hm measurableSet_Iic]
  split_ifs with hy
  · have hp : cdf s y ∈ Ioo (0:ℝ) 1 := (distribution hs).mass hy
    have he : fromNormal hs ⁻¹' Iic y =
        (fun x : ℝ => -x) ⁻¹' Iic (Normal.z (cdf s y)) := by
      ext x
      change fromNormal hs x ≤ y ↔ -x ≤ Normal.z (cdf s y)
      rw [← not_lt,← not_lt (a := Normal.z (cdf s y)),fromNormal,
        (distribution hs).gt hy (Normal.mass (-x)),Normal.lt hp]
      rfl
    rw [he,← Measure.map_apply (by fun_prop) measurableSet_Iic,hn]
    change (gaussianReal 0 1).real _ = _
    rw [← cdf_eq_real]
    exact Normal.inv hp
  · have he : fromNormal hs ⁻¹' Iic y = ∅ := by
      ext x
      simp only [mem_preimage,mem_Iic,notMem_empty,iff_false,not_le]
      exact (le_of_not_gt hy).trans_lt (from_pos hs x)
    simp [he]

theorem backward (hs : 0 < s) :
    (gammaMeasure s 1).map (toNormal s) = gaussianReal 0 1 := by
  rw [← forward hs,Measure.map_map (to_measurable hs) (from_measurable hs),
    show toNormal s ∘ fromNormal hs = id from funext (recover hs),Measure.map_id]

end GammaLaw
end Subthree.Regular
