import Subthree.LoebMaskLevel

/-! Uniform first-moment bounds transfer to the limiting integral. Disintegrate tests that can depend jointly on the types and observations. -/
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

theorem Converges.budget (h : Converges μ K g)
    (hb : ∀ᶠ i in U, (μ i).mean (fun w => |K i w|) ≤ b) :
    (∫ x, g x ∂law μ) ≤ 2*b := by
  refine le_of_tendsto (h.round_integrals (h.integrable hb)) (Eventually.of_forall fun n => ?_)
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_tendsto (label_limit μ ((grid n).tags K) fun a => ‖(grid n).decode a‖)
  exact hb.mono fun _ hi => (grid n).abs_graph hi

theorem conditional_error (hy : AEMeasurable Y (pairLaw μ)) (hf : Measurable f)
    (hi : Integrable (fun x => f (project p x,Y x)) (pairLaw μ)) :
    Integrable (fun z => ∫ ω, f (z,ω) ∂kernel μ p Y z) (typesLaw μ p) ∧
    (∫ z, ∫ ω, f (z,ω) ∂kernel μ p Y z ∂typesLaw μ p) =
      ∫ x, f (project p x,Y x) ∂pairLaw μ := by
  have hp := project_meas p
  have ht : Integrable f ((pairLaw μ).map fun x => (project p x,Y x)) :=
    (integrable_map_measure hf.aestronglyMeasurable (hp.aemeasurable.prodMk hy)).mpr hi
  have he := ht.integral_condDistrib_map hp.aemeasurable hy
  refine ⟨he,?_⟩
  rw [typesLaw,integral_map hp.aemeasurable he.aestronglyMeasurable,
    ← integral_congr_ae (condExp_prod_ae_eq_integral_condDistrib hp hy hf.stronglyMeasurable hi),
    integral_condExp hp.comap_le]

end Subthree.Frob.Loeb
