import Subthree.MeckeWeights

/-! The equality of biased and shifted measures holds on every larger finite projection. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
open ProbabilityTheory
variable {M : J → Ω → ℕ} {b : ℝ}
variable {S T : Finset A} {d : A → ℕ}

variable [IsFiniteMeasure μ]

lemma FactorialLaw.project_shift (h : FactorialLaw μ N) (ht : S ⊆ T)
    (hd : ∀ a ∉ S, d a = 0) (f : (↥T → ℕ) → ℝ≥0∞) :
    ∫⁻ v, density S d v * f (project T v) ∂μ.map (state N) =
      factor μ N S d * ∫⁻ v, f (project T (v+d)) ∂μ.map (state N) := by
  have hm := measurable_of_countable f
  have he : Measurable (fun v : A → ℕ => v+d) := measurable_id'.add measurable_const
  rw [lintegral_map (f := fun v => density S d v * f (project T v)) ((density_meas S d).mul (hm.comp (project_meas T))) h.state_meas,
    lintegral_map (f := fun v => f (project T (v+d))) (hm.comp ((project_meas T).comp he)) h.state_meas,factor_eq ht hd]
  simp_rw [density_eq ht hd]
  exact (h.mixed T).insert (fun a => h.meas _) _ f

lemma FactorialLaw.project_density (h : FactorialLaw μ N) (ht : S ⊆ T)
    (hd : ∀ a ∉ S, d a = 0) :
    ((μ.map (state N)).withDensity (density S d)).map (project T) =
      (factor μ N S d • (μ.map (state N)).map (fun v => v + d)).map (project T) := by
  have he : Measurable (fun v : A → ℕ => v+d) := measurable_id'.add measurable_const
  apply Measure.ext
  intro B hb
  rw [← lintegral_indicator_one hb,← lintegral_indicator_one hb]
  have hm : Measurable (B.indicator (1 : (↥T → ℕ) → ℝ≥0∞)) := measurable_const.indicator hb
  rw [lintegral_map hm (project_meas T),lintegral_map hm (project_meas T),
    lintegral_withDensity_eq_lintegral_mul (g := fun v => B.indicator 1 (project T v)) _ (density_meas S d) (hm.comp (project_meas T)),
    lintegral_smul_measure,lintegral_map (f := fun v => B.indicator 1 (project T v)) (hm.comp (project_meas T)) he]
  exact h.project_shift ht hd (B.indicator 1)

end Subthree.Poisson
