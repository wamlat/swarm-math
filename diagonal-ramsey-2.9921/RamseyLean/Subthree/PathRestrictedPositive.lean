import Subthree.PathRestrictedIntegral

/-! Integrability and equality of the real integrals for nonnegative tests on the restricted joint measure. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S : Set Space} {B : Set (Fin k → Space)}
  {f : Ω × (Fin k → Space) → ℝ}

theorem Paths.realSum_pos (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S)
    (hb : MeasurableSet B) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : IntegrableOn f (Prod.snd ⁻¹' B) (D.joint r S k P)) :
    Integrable (D.realSum r S B f) P ∧
      (∫ ω, D.realSum r S B f ω ∂P) = ∫ p in Prod.snd ⁻¹' B, f p ∂D.joint r S k P := by
  have hm := (D.realSum_meas r hs hb hf).aestronglyMeasurable (μ := P)
  have hp : 0 ≤ᵐ[P] D.realSum r S B f := Eventually.of_forall (D.realSum_nn r S B hn)
  have hg : 0 ≤ᵐ[(D.joint r S k P).restrict (Prod.snd ⁻¹' B)] f := Eventually.of_forall hn
  constructor
  · rw [← lintegral_ofReal_ne_top_iff_integrable hm hp,D.realSum_lintegral r hs hb hf hn]
    exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable hg).mpr hi
  rw [integral_eq_lintegral_of_nonneg_ae hp hm,
    integral_eq_lintegral_of_nonneg_ae hg hi.aestronglyMeasurable,
    D.realSum_lintegral r hs hb hf hn]

end Subthree.Frob.Prefix
