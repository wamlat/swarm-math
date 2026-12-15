import Subthree.GroupProduct

/-! Representations of the same graph observable in different common samples have the same conditional mean. -/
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

variable {K H : ∀ i, Pair W i → ℝ} {a b : Ω → ℝ}
  {T : ℕ → ∀ i, Pair W i → ℝ} {F : ℕ → Ω → ℝ}
variable {Ω' : Type} [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [Nonempty Ω']
  {Y' : Point (Pair W) → Ω'} {a' : Ω' → ℝ}

theorem Observed.unique (ha : Observed μ Y K a) (ha' : Observed μ Y' K a')
    (hs : Square (draws μ) K) (p : ℕ → Level W) (hy : AEMeasurable Y (pairLaw μ))
    (hy' : AEMeasurable Y' (pairLaw μ)) :
    ∀ᵐ z ∂typesLaw μ p, (∫ ω, a ω ∂kernel μ p Y z) = ∫ ω, a' ω ∂kernel μ p Y' z := by
  have hi := ha.conv.integrable hs.first.choose_spec
  have hi' := ha'.conv.integrable hs.first.choose_spec
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (conditional_int p hy ha.meas hi).1 (conditional_int p hy' ha'.meas hi').1
  intro S hm _
  rw [conditional_on hy ha.meas hi hm,conditional_on hy' ha'.meas hi' hm]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [ha.conv,ha'.conv] with x hx hx' using tendsto_nhds_unique hx hx'

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Ω'] [Nonempty Ω'] in
lemma Observed.lift (h : Observed μ Y K a) (Y' : Point (Pair W) → Ω')
    {pr : Ω' → Ω} (hp : Measurable pr) (he : ∀ x, pr (Y' x) = Y x) :
    Observed μ Y' K (a ∘ pr) := by
  refine ⟨h.meas.comp hp,?_⟩
  simp only [Function.comp_def,he]
  exact h.conv

end Subthree.Frob.Loeb
