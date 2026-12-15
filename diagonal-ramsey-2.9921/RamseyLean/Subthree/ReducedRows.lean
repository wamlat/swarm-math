import Subthree.MinimumRows

/-! The two remaining parts of the independent-law estimates. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel


structure Signs : Prop where
  pair : ∀ w, ∀ h : w ∈ pairs, Pattern (pairForm w h) (wide w.band) (narrow w.band)
  reverse : ∀ w, ∀ h : w ∈ pairs, Pattern (pairForm w h).flip (narrow w.band) (wide w.band)
  single : ∀ w, ∀ h : w ∈ solo, Pattern (soloForm w h) unitRange nullRange

structure ReducedBounds : Prop where
  pair : ∀ w, ∀ h : w ∈ pairs, Floor (wide w.band) (narrow w.band)
    (objective (pairForm w h) 0) w.bound
  single : ∀ w, ∀ h : w ∈ solo, Floor unitRange nullRange
    (objective (soloForm w h) 0) w.bound

theorem pair_valid (hs : Signs) (hf : ReducedBounds) (w : PairRow) (h : w ∈ pairs) : w.Valid := by
  intro ν η _ _ d e h₁ h₂ h₃ h₄ hd he
  have hv : Valid (wide w.band) d := ⟨⟨h₁,h₂⟩,hd⟩
  have hw : Valid (narrow w.band) e := ⟨⟨h₃,h₄⟩,he⟩
  have hh := spectral_floor le_rfl (cap_high w.band) (hs.pair w h) (hs.reverse w h)
    hv hw (hf.pair w h)
  have hu (n) := (he n).trans (cap_high w.band)
  rw [lintegral_congr (pair_score w h),expectation_nn _ d e hd hu]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by unfold PairRow.bound; positivity)).mpr hh

lemma solo_identity (w : SoloRow) (h : w ∈ solo) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∫⁻ x, w.score x ∂ν) =
      ∫⁻ x, ENNReal.ofReal (payoff (soloForm w h) x) ∂ν.prod (Measure.dirac 0) := by
  have hm : Measurable (fun x => ENNReal.ofReal (payoff (soloForm w h) x)) := by
    unfold payoff; fun_prop
  rw [Measure.prod_dirac,lintegral_map hm (by fun_prop)]
  exact lintegral_congr (solo_score w h)

theorem solo_valid (hs : Signs) (hf : ReducedBounds) (w : SoloRow) (h : w ∈ solo) : w.Valid := by
  intro ν _ d h₁ hd
  have hv : Valid unitRange d := ⟨⟨V_nonneg ν,h₁⟩,hd⟩
  have hh := spectral_floor le_rfl zero_le_one (hs.single w h) (no_pattern_needed _ _)
    hv point_valid (hf.single w h)
  rw [solo_identity w h,expectation_nn _ d point hd (fun _ => zero_le_one)]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by unfold SoloRow.bound; positivity)).mpr hh

theorem lower_bounds (hs : Signs) (hf : ReducedBounds) : FourierBounds :=
  ⟨pair_valid hs hf,solo_valid hs hf⟩

end Kernel

end Subthree.Marginal.Extreme
