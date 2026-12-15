import Subthree.RunAchieves

/-! An integrable comparison extends integrability and bounds the difference of both integrals on every event. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Prefix
variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}

lemma event_difference {f g h : Ω → ℝ} (hf : Integrable f ρ) (hg : AEMeasurable g ρ)
    (hh : Integrable h ρ) (he : ∀ x, |f x - g x| ≤ h x) :
    Integrable g ρ ∧ ∀ S : Set Ω,
      |(∫ x in S, f x ∂ρ) - ∫ x in S, g x ∂ρ| ≤ ∫ x, h x ∂ρ := by
  have hi : Integrable (fun x => f x - g x) ρ :=
    hh.mono' (hf.aemeasurable.sub hg).aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (he x))
  have hj : Integrable g ρ := by
    simpa only [Pi.sub_def,sub_sub_cancel] using hf.sub hi
  refine ⟨hj,fun S => ?_⟩
  rw [← integral_sub hf.integrableOn hj.integrableOn,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hh.integrableOn
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (he x))).trans
      (integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun x => (abs_nonneg _).trans (he x)) hh)

end Subthree.Frob.Loeb
