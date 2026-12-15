import Subthree.LoebAtomOrder

/-! Localized lower bounds for signed finite graph tests pass through disintegration. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {P : Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Types p × Ω → ℝ}
  {K : ∀ i, W i → ℝ} {g : Point W → ℝ} {b : ℝ}

theorem rect_nonneg (hp : Monotone p) (hy : AEMeasurable Y (pairLaw μ))
    {f : Ω → ℝ} (hf : Measurable f) {K : ∀ i, Pair W i → ℝ}
    (hc : Converges (draws μ) K (fun x => f (Y x))) (hs : Square (draws μ) K)
    (hr : ∀ E F : Event W, ∃ a : ℝ, 0 ≤ a ∧
      Tendsto (fun i => (draws μ i).mean (masked (box E F) K i)) U (𝓝 a)) :
    ∀ᵐ z ∂typesLaw μ p, 0 ≤ ∫ ω, f ω ∂kernel μ p Y z := by
  have h := hc.integrable hs.first.choose_spec
  apply atoms_nonneg hp hf.stronglyMeasurable.integral_kernel.measurable
    (conditional_int p hy hf h).1
  intro n a b
  rw [conditional_on hy hf h ((path μ hp).atom_meas n a b),sample_atom]
  obtain ⟨v,hv,ht⟩ := hr ((p n).event a) ((p n).event b)
  exact hv.trans_eq (tendsto_nhds_unique ht (hc.on_event hs _))

end Subthree.Frob.Loeb
