import Subthree.PathTotals

/-! Integrability and the first moment identity for nonnegative functions on selected marks. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}

lemma Paths.total_nonneg (D : Paths Ω) (r : ℕ) (S : Set Space) (hn : ∀ y, 0 ≤ f y) (ω : Ω) :
    0 ≤ D.total r S f ω := sum_nonneg fun _ _ => hn _

lemma Paths.integrate_pos (D : Paths Ω) (P : Measure Ω) (r : ℕ) (hs : MeasurableSet S)
    (hf : Measurable f) (hn : ∀ y, 0 ≤ f y) :
    ∫⁻ ω, ENNReal.ofReal (D.total r S f ω) ∂P =
      ∫⁻ y in visible r ∩ S, ENNReal.ofReal (f y) ∂D.intensity P := by
  rw [D.integrate P r hs hf.ennreal_ofReal]
  exact lintegral_congr fun _ => ENNReal.ofReal_sum_of_nonneg fun _ _ => hn _

lemma Paths.integrable_pos (D : Paths Ω) (P : Measure Ω) (r : ℕ) (hs : MeasurableSet S)
    (hf : Measurable f) (hn : ∀ y, 0 ≤ f y) :
    Integrable (D.total r S f) P ↔ IntegrableOn f (visible r ∩ S) (D.intensity P) := by
  rw [Integrable,IntegrableOn,Integrable,
    hasFiniteIntegral_iff_ofReal (Eventually.of_forall (D.total_nonneg r S hn)),
    hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn),D.integrate_pos P r hs hf hn,
    and_iff_right (D.total_meas r hs hf).aestronglyMeasurable,
    and_iff_right hf.aestronglyMeasurable]

theorem Paths.integral_pos (D : Paths Ω) (P : Measure Ω) (r : ℕ) (hs : MeasurableSet S)
    (hf : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (hi : IntegrableOn f (visible r ∩ S) (D.intensity P)) :
    ∫ ω, D.total r S f ω ∂P = ∫ y in visible r ∩ S, f y ∂D.intensity P := by
  have hh := D.integrate_pos P r hs hf hn
  rw [← ofReal_integral_eq_lintegral_ofReal ((D.integrable_pos P r hs hf hn).mpr hi)
    (Eventually.of_forall (D.total_nonneg r S hn)),
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)] at hh
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (D.total_nonneg r S hn))
    (integral_nonneg hn)).mp hh

end Subthree.Frob.Prefix
