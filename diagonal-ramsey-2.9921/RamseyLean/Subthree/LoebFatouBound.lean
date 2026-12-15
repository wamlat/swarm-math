import Subthree.RunWeightedGap

/-! Pass an eventual first-moment upper bound to an almost sure limit and retain the same constant. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Prefix
variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}

lemma fatou_budget {G : ℕ → Ω → ℝ} {H : Ω → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ᵐ x ∂ρ, Tendsto (fun n => G n x) atTop (𝓝 (H x)))
    (hi : ∀ n, Integrable (G n) ρ)
    (hb : ∀ n, (∫ x, ‖G n x‖ ∂ρ) ≤ C) :
    Integrable H ρ ∧ (∫ x, H x ∂ρ) ≤ C := by
  have ht := fatou_int he hi hb
  refine ⟨ht,?_⟩
  have hl := lintegral_liminf_le' (u := atTop)
    (fun n => (hi n).aestronglyMeasurable.aemeasurable.enorm)
  have ha : (∫⁻ z, ‖H z‖ₑ ∂ρ) = ∫⁻ z, liminf (fun n => ‖G n z‖ₑ) atTop ∂ρ := by
    apply lintegral_congr_ae
    filter_upwards [he] with z hz using hz.enorm.liminf_eq.symm
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  rw [← ENNReal.ofReal_le_ofReal_iff hc,ofReal_integral_norm_eq_lintegral_enorm ht,ha]
  apply hl.trans
  refine liminf_le_of_le (by isBoundedDefault) ?_
  intro b hb'
  obtain ⟨n,hn⟩ := hb'.exists
  exact hn.trans ((ofReal_integral_norm_eq_lintegral_enorm (hi n)).symm.le.trans
    (ENNReal.ofReal_le_ofReal (hb n)))

end Subthree.Frob.Loeb
