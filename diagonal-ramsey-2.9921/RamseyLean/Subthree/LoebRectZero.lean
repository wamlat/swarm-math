import Subthree.RunReadParts

/-! Integrable limits of tests vanishing on finite rectangles have conditional mean zero on every nested type space. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f g : Ω → ℝ}

theorem conditional_zero (hp : Monotone p) (hy : AEMeasurable Y (pairLaw μ))
    (hf : Measurable f) (hi : Integrable (fun x => f (Y x)) (pairLaw μ))
    (hz : ∀ E F : Event W, (∫ x in lift (box E F), f (Y x) ∂pairLaw μ) = 0) :
    ∀ᵐ z ∂typesLaw μ p, Integrable f (kernel μ p Y z) ∧ (∫ ω, f ω ∂kernel μ p Y z) = 0 := by
  obtain ⟨hm,hn⟩ := conditional_int p hy hf hi
  apply hn.and
  apply atom_unique hp hm (integrable_const (0:ℝ))
  intro n a b
  rw [conditional_on hy hf hi ((path μ hp).atom_meas n a b),sample_atom,hz,setIntegral_const,
    smul_zero]

theorem rect_zero (hp : Monotone p) (hy : AEMeasurable Y (pairLaw μ))
    (hf : Measurable f) {K : ∀ i, Pair W i → ℝ}
    (hc : Converges (draws μ) K (fun x => f (Y x))) (hs : Square (draws μ) K)
    (hr : ∀ E F : Event W, Tendsto (fun i => (draws μ i).mean (masked (box E F) K i)) U (𝓝 0)) :
    ∀ᵐ z ∂typesLaw μ p, Integrable f (kernel μ p Y z) ∧ (∫ ω, f ω ∂kernel μ p Y z) = 0 :=
  conditional_zero hp hy hf (hc.integrable hs.first.choose_spec)
    fun E F => tendsto_nhds_unique (hc.on_event hs (box E F)) (hr E F)

end Subthree.Frob.Loeb
