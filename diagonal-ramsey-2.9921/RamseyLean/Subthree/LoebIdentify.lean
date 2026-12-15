import Subthree.LoebCondition

/-! Identification of conditional moments from the actual integrals of the rectangular tests. -/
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
  {Y : Point (Pair W) → Ω} {f : Ω → ℝ}

lemma sample_atom (hp : Monotone p) (a b : (p n).Label) :
    project p ⁻¹' (path μ hp).atom n a b =
      lift (box ((p n).event a) ((p n).event b)) := by
  rw [path_atom,← links_event]
  exact label_set (links (p n)).tag {(a,b)}

def Represents (T : TestArray μ) (Y : Point (Pair W) → Ω) (f : Ω → ℝ) : Prop :=
  Measurable f ∧ Integrable (fun x => f (Y x)) (pairLaw μ) ∧
    ∀ E F, Tendsto (actual T.X T.Y E F) U
      (𝓝 (∫ x in lift (box E F), f (Y x) ∂pairLaw μ))

theorem identify (hp : Monotone p) (hy : AEMeasurable Y (pairLaw μ))
    {T : TestArray μ} (ht : T.ready p) (h : Represents T Y f) :
    ∀ᵐ z ∂typesLaw μ p, Integrable f (kernel μ p Y z) ∧
      (∫ ω, f ω ∂kernel μ p Y z) = (path μ hp).atLimit (momentCell T.X T.Y) z := by
  obtain ⟨hi,hj⟩ := conditional_int p hy h.1 h.2.1
  have hv := TestArray.fits (path μ hp) ht
  apply hj.and
  apply atom_unique hp hi hv.regular.integrable
  intro n a b
  rw [conditional_on hy h.1 h.2.1 ((path μ hp).atom_meas n a b),sample_atom]
  exact tendsto_nhds_unique (h.2.2 _ _) (hv.matched n a b)

end Subthree.Frob.Loeb
