import Subthree.GroupDominated

/-! A measurable coordinate of a joint observation representing a scalar graph limit. -/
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

structure Observed (μ : ∀ i, Weights (W i)) (Y : Point (Pair W) → Ω)
    (K : ∀ i, Pair W i → ℝ) (f : Ω → ℝ) : Prop where
  meas : Measurable f
  conv : Converges (draws μ) K (fun x => f (Y x))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma Observed.pow (h : Observed μ Y K a) (d : ℕ) :
    Observed μ Y (fun i w => K i w ^ d) (fun ω => a ω ^ d) :=
  ⟨h.meas.pow_const d,h.conv.mono fun _ hi => hi.pow d⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma Observed.bound (ha : Observed μ Y K a) (hb : Observed μ Y H b)
    (h : ∀ i w, 0 ≤ K i w ∧ K i w ≤ H i w) :
    ∀ᵐ x ∂pairLaw μ, |a (Y x)| ≤ b (Y x) := by
  filter_upwards [ha.conv,hb.conv] with x hx hy
  exact le_of_tendsto_of_tendsto hx.abs hy (Eventually.of_forall fun i =>
    (abs_of_nonneg (h i (x.val i)).1).le.trans (h i (x.val i)).2)

lemma Observed.integrable (ha : Observed μ Y K a) (hs : Square (draws μ) K)
    (p : ℕ → Level W) (hy : AEMeasurable Y (pairLaw μ)) :
    ∀ᵐ z ∂typesLaw μ p, Integrable a (kernel μ p Y z) :=
  (conditional_int p hy ha.meas (ha.conv.integrable hs.first.choose_spec)).2

end Subthree.Frob.Loeb
