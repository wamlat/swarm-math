import Subthree.WordFactor

/-! Equality of all rectangular integrals with a type function identifies the conditional mean on every monotone refinement. -/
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

theorem conditional_match (hp : Monotone p) (hy : AEMeasurable Y (pairLaw μ))
    (hf : Measurable f) (hi : Integrable (fun x => f (Y x)) (pairLaw μ))
    (hg : Measurable g) (hj : Integrable (fun x => g (project p x)) (pairLaw μ))
    (h : ∀ E F : Event W, (∫ x in lift (box E F), f (Y x) ∂pairLaw μ) =
      ∫ x in lift (box E F), g (project p x) ∂pairLaw μ) :
    ∀ᵐ z ∂typesLaw μ p, Integrable f (kernel μ p Y z) ∧
      (∫ ω, f ω ∂kernel μ p Y z) = g z := by
  obtain ⟨hm,hn⟩ := conditional_int p hy hf hi
  have ht : Integrable g (typesLaw μ p) :=
    (integrable_map_measure hg.aestronglyMeasurable (project_meas p).aemeasurable).mpr hj
  apply hn.and
  apply atom_unique hp hm ht
  intro n a b
  have ha := (path μ hp).atom_meas n a b
  rw [conditional_on hy hf hi ha,sample_atom,h]
  rw [← sample_atom (μ := μ) hp a b]
  exact (setIntegral_map ha hg.aestronglyMeasurable (project_meas p).aemeasurable).symm

end Subthree.Frob.Loeb
