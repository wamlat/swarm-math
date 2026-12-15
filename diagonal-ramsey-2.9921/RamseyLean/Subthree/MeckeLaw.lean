import Subthree.MeckeBoxTest

/-! The multivariate Mecke identity on the full path space, retaining the auxiliary variable and the ordered tuple. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

variable [IsFiniteMeasure P]

theorem Paths.Law.mecke (hp : D.Law P) (hg : Measurable G)
    (hi : D.Independent P G) (r k : ℕ) :
    (D.joint r Set.univ k P).map (D.original G) =
      (P.prod (D.draw r k P)).map (D.inserted G) := by
  have := hp.joint_finite r k MeasurableSet.univ
  apply View.law_eq r
  intro s h
  apply Measure.ext
  intro B hb
  have hm : Measurable (B.indicator (1 : Report Ξ k s → ℝ≥0∞)) := measurable_const.indicator hb
  rw [← lintegral_indicator_one hb,← lintegral_indicator_one hb,
    Measure.map_map (View.read_meas s) (D.original_meas hg),
    Measure.map_map (View.read_meas s) (D.inserted_meas hg),
    lintegral_map hm ((View.read_meas s).comp (D.original_meas hg)),
    lintegral_map hm ((View.read_meas s).comp (D.inserted_meas hg)),
    boxes_sum s,boxes_sum s (P.prod _)]
  exact tsum_congr fun a => hp.report_box hg hi h a hm

end Subthree.Frob.Prefix
