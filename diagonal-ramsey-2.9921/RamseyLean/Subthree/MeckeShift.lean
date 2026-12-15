import Subthree.MeckeMass

/-! The finite vector insertion identity for every nonnegative test, by reindexing the sum over count vectors. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
open ProbabilityTheory
variable {M : J → Ω → ℕ} {b : ℝ}

theorem factorials.bias [IsFiniteMeasure μ] (h : factorials μ M)
    (hm : ∀ j, Measurable (M j)) (d : J → ℕ) (f : (J → ℕ) → ℝ≥0∞) :
    ∫⁻ v, weight d v * f v ∂μ.map (fun ω j => M j ω) =
      means μ M d * ∫⁻ v, f (v+d) ∂μ.map (fun ω j => M j ω) := by
  let ν := μ.map (fun ω j => M j ω)
  have hinj : Function.Injective (fun v : J → ℕ => v + d) := fun _ _ he => add_right_cancel he
  have hs : Function.support (fun v => weight d v * f v * ν {v}) ⊆
      Set.range (fun v => v + d) := by
    intro v hv
    apply weight_range
    intro hz
    exact hv (by simp only [hz,zero_mul])
  rw [lintegral_countable',lintegral_countable',← hinj.tsum_eq hs,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro v
  change weight d (v+d) * f (v+d) * ν {v+d} = means μ M d * (f (v+d) * ν {v})
  calc
    _ = ν {v+d} * weight d (v+d) * f (v+d) := by ac_rfl
    _ = means μ M d * ν {v} * f (v+d) := congrArg (· * f (v+d)) (h.shift hm d v)
    _ = _ := by ac_rfl

theorem factorials.insert [IsFiniteMeasure μ] (h : factorials μ M)
    (hm : ∀ j, Measurable (M j)) (d : J → ℕ) (f : (J → ℕ) → ℝ≥0∞) :
    ∫⁻ ω, weight d (fun j => M j ω) * f (fun j => M j ω) ∂μ =
      means μ M d * ∫⁻ ω, f ((fun j => M j ω)+d) ∂μ := by
  have ht := h.bias hm d f
  have hx : Measurable (fun ω j => M j ω) := Measurable.of_eval hm
  rwa [lintegral_map (measurable_of_countable _) hx,
    lintegral_map (measurable_of_countable _) hx] at ht

end Subthree.Poisson
