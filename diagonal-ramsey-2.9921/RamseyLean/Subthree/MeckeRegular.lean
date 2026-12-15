import Subthree.MeckeArray

/-! Insertion preserves an independent auxiliary variable inside arbitrary nonnegative joint tests. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
open ProbabilityTheory
variable {M : J → Ω → ℕ} {b : ℝ}
variable {S T : Finset A} {d : A → ℕ}

variable [IsFiniteMeasure μ] {Ξ : Type} [MeasurableSpace Ξ] {G : Ω → Ξ}

theorem FactorialLaw.with_regular (h : FactorialLaw μ N) (hd : ∀ a ∉ S, d a = 0)
    (hg : Measurable G) (hi : IndepFun G (state N) μ)
    {H : Ξ × (A → ℕ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, density S d (state N ω) * H (G ω,state N ω) ∂μ =
      factor μ N S d * ∫⁻ ω, H (G ω,state N ω + d) ∂μ := by
  have e (f : Ξ × (A → ℕ) → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ ω, f (G ω,state N ω) ∂μ =
        ∫⁻ x, ∫⁻ v, f (x,v) ∂μ.map (state N) ∂μ.map G := by
    rw [← lintegral_map hf (hg.prodMk h.state_meas),
      hi.map_prod_eq_prod_map_map hg.aemeasurable h.state_meas.aemeasurable,
      lintegral_prod _ hf.aemeasurable]
  rw [e (fun z => density S d z.2 * H z) (((density_meas S d).comp measurable_snd).mul hH),
    e (fun z => H (z.1,z.2+d)) (hH.comp (measurable_fst.prodMk
      (measurable_snd.add measurable_const))),
    ← lintegral_const_mul' _ _ (factor_finite μ N S d)]
  exact lintegral_congr fun x => h.shift_integral hd
    (f := fun v => H (x,v)) (hH.comp (measurable_const.prodMk measurable_id'))

end Subthree.Poisson
