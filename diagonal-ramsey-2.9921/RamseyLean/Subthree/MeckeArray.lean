import Subthree.MeckeFinite

/-! Factorial bias is insertion on the entire count array, also when a selected intensity vanishes. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
open ProbabilityTheory
variable {M : J → Ω → ℕ} {b : ℝ}
variable {S T : Finset A} {d : A → ℕ}

variable [IsFiniteMeasure μ]

theorem FactorialLaw.vector_shift (h : FactorialLaw μ N) (hd : ∀ a ∉ S, d a = 0) :
    (μ.map (state N)).withDensity (density S d) =
      factor μ N S d • (μ.map (state N)).map (fun v => v + d) := by
  have : IsFiniteMeasure (factor μ N S d • (μ.map (state N)).map (fun v => v+d)) :=
    ⟨by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top (factor_finite μ N S d).lt_top (measure_lt_top _ _)⟩
  symm
  exact project_ext S (fun _ ht => (h.project_density ht hd).symm)

theorem FactorialLaw.shift_integral (h : FactorialLaw μ N) (hd : ∀ a ∉ S, d a = 0)
    {f : (A → ℕ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, density S d v * f v ∂μ.map (state N) =
      factor μ N S d * ∫⁻ v, f (v+d) ∂μ.map (state N) := by
  have he : Measurable (fun v : A → ℕ => v+d) := measurable_id'.add measurable_const
  change (∫⁻ v, (density S d * f) v ∂μ.map (state N)) = _
  rw [← lintegral_withDensity_eq_lintegral_mul _ (density_meas S d) hf,
    h.vector_shift hd,lintegral_smul_measure,lintegral_map hf he,smul_eq_mul]

end Subthree.Poisson
