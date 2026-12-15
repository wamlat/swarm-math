import Subthree.LoebNormalLaw

/-! Normality of a random variable from its integrated powers, including the degenerate case. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {v : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {g : Ω → ℝ}

theorem scalar_normal (hi : ∀ n : ℕ, Integrable (fun ω => g ω ^ n) ν)
    (hz : (∫ ω, g ω ∂ν) = 0)
    (hs : ∀ n : ℕ, (∫ ω, g ω ^ (n+2) ∂ν) =
      (n+1 : ℝ) * (∫ ω, g ω ^ 2 ∂ν) * (∫ ω, g ω ^ n ∂ν)) :
    ν.map g = gaussianReal 0 (∫ ω, g ω ^ 2 ∂ν).toNNReal := by
  have hm : AEMeasurable g ν := by simpa using (hi 1).aemeasurable
  have hprob : IsProbabilityMeasure (ν.map g) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩
  have he (n : ℕ) : Wick.raw (ν.map g) n = ∫ ω, g ω ^ n ∂ν :=
    integral_map hm (by fun_prop)
  apply NormalRec.normal _ (integral_nonneg fun _ => sq_nonneg _)
  constructor
  · intro k
    exact (integrable_map_measure (by fun_prop) hm).mpr (hi k)
  · simpa only [he,pow_one] using hz
  intro k
  rw [he,he]
  exact hs k

end Subthree.Frob.Loeb
