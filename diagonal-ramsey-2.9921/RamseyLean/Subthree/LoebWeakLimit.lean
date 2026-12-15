import Subthree.LoebLinearCov

/-! Almost sure convergence gives convergence against bounded continuous tests on the pushforward measure. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {G H : Type} [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [MetricSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {X : Ω → G} {Y : Ω → H} {x : ℕ → Ω → G} {y : ℕ → Ω → H}

omit [SecondCountableTopology G] in
lemma test_ae_limit [IsFiniteMeasure ν] (m : Measurable X) (mx : ∀ i, Measurable (x i))
    (hx : ∀ᵐ ω ∂ν, Tendsto (fun i => x i ω) atTop (𝓝 (X ω)))
    (f : BoundedContinuousFunction G ℝ) :
    Tendsto (fun i => ∫ z, f z ∂ν.map (x i)) atTop (𝓝 (∫ z, f z ∂ν.map X)) := by
  have he (i : ℕ) : (∫ z, f z ∂ν.map (x i)) = ∫ ω, f (x i ω) ∂ν :=
    integral_map (mx i).aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [he,integral_map m.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun i => (f.continuous.measurable.comp (mx i)).aestronglyMeasurable) (integrable_const _)
    (fun i => Eventually.of_forall fun ω => f.norm_coe_le_norm (x i ω))
    (hx.mono fun ω hw => (f.continuous.tendsto (X ω)).comp hw)

end Subthree.Frob.Loeb
