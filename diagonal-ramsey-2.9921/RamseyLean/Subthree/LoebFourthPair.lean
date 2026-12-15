import Subthree.LoebWeightedStable

/-! Separate fourth moments suffice for the square bound on the product. -/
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

variable {K H X : ∀ i, Pair W i → ℝ} {a b c : Ω → ℝ}
  {T : ℕ → ∀ i, Pair W i → ℝ} {F : ℕ → Ω → ℝ}

omit [∀ i, Nonempty (W i)] in
lemma fourth_pair (ha : Square (draws μ) (fun i w => K i w ^ 2))
    (hb : Square (draws μ) (fun i w => H i w ^ 2)) :
    Square (draws μ) (fun i w => K i w * H i w) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨A + B,?_⟩
  filter_upwards [hA,hB] with i hu hv
  rw [abs_of_nonneg (Weights.mean_nonneg _ fun _ => sq_nonneg _)]
  refine le_trans ?_ (add_le_add ((le_abs_self _).trans hu) ((le_abs_self _).trans hv))
  rw [← Weights.mean_add]
  apply Weights.mean_mono
  intro w
  rw [mul_pow]
  nlinarith only [sq_nonneg (K i w ^ 2 - H i w ^ 2),sq_nonneg (K i w ^ 2),sq_nonneg (H i w ^ 2)]

end Subthree.Frob.Loeb
