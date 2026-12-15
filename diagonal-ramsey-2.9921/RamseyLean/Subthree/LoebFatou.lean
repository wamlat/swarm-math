import Subthree.LoebGrid

/-! The limit of integrable real functions with uniformly bounded first moments is integrable. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable {f : ∀ i, W i → ℝ} {g : Point W → ℝ} {x : Point W} {C δ : ℝ}

theorem fatou_int {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} {F : ℕ → Z → ℝ}
    {G : Z → ℝ} (h : ∀ᵐ z ∂ρ, Tendsto (fun n => F n z) atTop (𝓝 (G z)))
    (hi : ∀ n, Integrable (F n) ρ) (hb : ∀ n, (∫ z, ‖F n z‖ ∂ρ) ≤ C) :
    Integrable G ρ := by
  have hm := fun n => (hi n).aestronglyMeasurable
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ hm h,?_⟩
  have hl := lintegral_liminf_le' (u := atTop)
    (fun n => (hi n).aestronglyMeasurable.aemeasurable.enorm)
  have he : (∫⁻ z, ‖G z‖ₑ ∂ρ) =
      ∫⁻ z, liminf (fun n => ‖F n z‖ₑ) atTop ∂ρ := by
    apply lintegral_congr_ae
    filter_upwards [h] with z hz
    exact hz.enorm.liminf_eq.symm
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
  refine he.le.trans (hl.trans ?_)
  refine liminf_le_of_le (by isBoundedDefault) ?_
  intro b hb'
  obtain ⟨n,hn⟩ := hb'.exists
  exact hn.trans <|
    (ofReal_integral_norm_eq_lintegral_enorm (hi n)).symm.le.trans (ENNReal.ofReal_le_ofReal (hb n))

end Subthree.Frob.Loeb
