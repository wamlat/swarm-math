import Subthree.PathIntensity

/-! Integrals on prefixes are expectations of finite sums over the observed groups. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}

lemma Paths.sum_visible (D : Paths Ω) (r : ℕ) (ω : Ω) (f : Space → ℝ≥0∞) :
    ∑' k, (visible r).indicator f (D.track k ω) =
      ∑ k ∈ range (D.data ω r).size, f (D.track k ω) := by
  rw [tsum_eq_sum (s := range (D.data ω r).size)]
  · exact sum_congr rfl fun k hk =>
      Set.indicator_of_mem ((D.visible_iff r k ω).mpr (mem_range.mp hk)) _
  exact fun k hk => Set.indicator_of_notMem
    (fun he => hk (mem_range.mpr ((D.visible_iff r k ω).mp he))) _

lemma Paths.integrate_visible (D : Paths Ω) (P : Measure Ω) (r : ℕ) {f : Space → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y in visible r, f y ∂D.intensity P =
      ∫⁻ ω, ∑ k ∈ range (D.data ω r).size, f (D.track k ω) ∂P := by
  rw [← lintegral_indicator (visible_meas r),D.lintegral P (hf.indicator (visible_meas r))
    (Set.indicator_of_notMem (fun hz => visible_nonzero r hz rfl) f)]
  exact lintegral_congr fun ω => D.sum_visible r ω f

lemma Paths.visible_mass (D : Paths Ω) (P : Measure Ω) (r : ℕ) :
    D.intensity P (visible r) = ∫⁻ ω, ((D.data ω r).size:ℝ≥0∞) ∂P := by
  simpa [lintegral_const,Measure.restrict_apply] using
    D.integrate_visible P r (measurable_const (a := (1:ℝ≥0∞)))

end Subthree.Frob.Prefix
