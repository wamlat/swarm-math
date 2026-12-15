import Subthree.LoebChebyshev

/-! A form of association directly in terms of the integrals of each random variable. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}

theorem association_iff [IsFiniteMeasure ν] (hx : Measurable X) (hy : Measurable Y) :
    Compare.Associated (ν.map fun ω => (X ω,Y ω)) ↔
      ∀ f g : ℝ → ℝ≥0∞, Measurable f → Measurable g → Monotone f → Monotone g →
        (∫⁻ ω, f (X ω) ∂ν) * (∫⁻ ω, g (Y ω) ∂ν) ≤
          ∫⁻ ω, f (X ω) * g (Y ω) ∂ν := by
  unfold Compare.Associated
  refine forall_congr' fun f => forall_congr' fun g =>
    forall_congr' fun hf => forall_congr' fun hg => ?_
  have hm : Measurable fun a : Plane => f a.1 * g a.2 :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [Compare.independent,Measure.map_map measurable_fst (hx.prodMk hy),
    Measure.map_map measurable_snd (hx.prodMk hy),
    lintegral_prod_mul hf.aemeasurable hg.aemeasurable,lintegral_map hm (hx.prodMk hy),
    lintegral_map hf (measurable_fst.comp (hx.prodMk hy)),
    lintegral_map hg (measurable_snd.comp (hx.prodMk hy))]
  rfl

end Subthree.Frob.Loeb
