import Subthree.PointCompensate

/-! The map from finite prefix jumps to their compensated sums preserves exact L² distances. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}
open Loeb
variable {Λ : Measure Space}
variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma norm_second {X : Ω → ℝ} (hx : MemLp X 2 P) :
    eLpNorm X 2 P = ENNReal.ofReal (Real.sqrt (second P X)) := by
  rw [second_toLp hx,Real.sqrt_sq (norm_nonneg _),Lp.norm_toLp,
    ENNReal.ofReal_toReal hx.eLpNorm_ne_top]

theorem Paths.Law.compensate_iso (hp : D.Law P)
    (hf : Supported (D.intensity P) r f) :
    MemLp (D.compensate P r f) 2 P ∧
      second P (D.compensate P r f) = second (D.intensity P) f := by
  have ht := hp.isometry r MeasurableSet.univ hf.meas
    hf.integrable.integrableOn hf.square.integrableOn
  rw [hf.center,Set.inter_univ,hf.second] at ht
  exact ht

lemma Paths.Law.compensate_norm (hp : D.Law P)
    (hf : Supported (D.intensity P) r f) :
    eLpNorm (D.compensate P r f) 2 P = eLpNorm f 2 (D.intensity P) := by
  obtain ⟨hi,he⟩ := hp.compensate_iso hf
  rw [norm_second hi,norm_second hf.lp,he]

theorem Paths.Law.distance (hp : D.Law P)
    (hf : Supported (D.intensity P) r f) (hg : Supported (D.intensity P) s g) :
    eLpNorm (D.compensate P r f - D.compensate P s g) 2 P =
      eLpNorm (f-g) 2 (D.intensity P) := by
  rw [hf.difference hg]
  exact hp.compensate_norm ((hf.mono (le_max_left _ _)).sub (hg.mono (le_max_right _ _)))

end Subthree.Frob.Prefix
