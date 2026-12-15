import Subthree.GroupSelectionBounds

/-! Disintegration of almost sure properties of the common sample, including eventual equality of a sequence of observations. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Ω → ℝ} {g : Types p → ℝ}

theorem on_fibres (p : ℕ → Level W) (hy : AEMeasurable Y (pairLaw μ))
    {P : Ω → Prop} (hp : MeasurableSet {ω | P ω}) (h : ∀ᵐ x ∂pairLaw μ, P (Y x)) :
    ∀ᵐ z ∂typesLaw μ p, ∀ᵐ ω ∂kernel μ p Y z, P ω := by
  apply Measure.ae_ae_of_ae_comp
  rw [typesLaw,kernel,condDistrib_comp_map (project_meas p).aemeasurable hy]
  exact (ae_map_iff hy hp).mpr h

theorem stable_on_fibres (p : ℕ → Level W) (hy : AEMeasurable Y (pairLaw μ))
    {F : ℕ → Ω → ℝ} (hF : ∀ r, Measurable (F r)) (hf : Measurable f)
    (h : ∀ᵐ x ∂pairLaw μ, ∀ᶠ r in atTop, F r (Y x) = f (Y x)) :
    ∀ᵐ z ∂typesLaw μ p, ∀ᵐ ω ∂kernel μ p Y z, ∀ᶠ r in atTop, F r ω = f ω := by
  refine on_fibres p hy (P := fun ω => ∀ᶠ r in atTop, F r ω = f ω) ?_ h
  simp only [eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun r =>
    MeasurableSet.iInter fun _ => measurableSet_eq_fun (hF r) hf

end Subthree.Frob.Loeb
