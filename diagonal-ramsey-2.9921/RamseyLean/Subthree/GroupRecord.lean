import Subthree.GroupMultiplicities

/-! For discrete observables keep the full eventual equality along the graph indices. -/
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
variable {I : Type} [MeasurableSpace I] {s : ∀ i, Pair W i → I} {t : Ω → I}

structure Recorded (μ : ∀ i, Weights (W i)) (Y : Point (Pair W) → Ω)
    (s : ∀ i, Pair W i → I) (t : Ω → I) : Prop where
  meas : Measurable t
  exact_value : ∀ᵐ x ∂pairLaw μ, ∀ᶠ i in U, s i (x.val i) = t (Y x)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma Recorded.map (h : Recorded μ Y s t) {J : Type} [MeasurableSpace J]
    {f : I → J} (hf : Measurable f) :
    Recorded μ Y (fun i w => f (s i w)) (fun ω => f (t ω)) :=
  ⟨hf.comp h.meas,h.exact_value.mono fun _ hx => hx.mono fun _ hi => congrArg f hi⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma Recorded.read (h : Recorded μ Y s t) {f : I → ℝ} (hf : Measurable f) :
    Observed μ Y (fun i w => f (s i w)) (fun ω => f (t ω)) := by
  refine ⟨hf.comp h.meas,?_⟩
  filter_upwards [h.exact_value] with x hx
  exact tendsto_const_nhds.congr' (hx.mono fun _ hi => (congrArg f hi).symm)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma Recorded.count {s : ∀ i, Pair W i → ℕ} {t : Ω → ℕ} (h : Recorded μ Y s t) :
    Observed μ Y (fun i w => (s i w:ℝ)) (fun ω => (t ω:ℝ)) :=
  h.read (measurable_of_countable _)

end Subthree.Frob.Loeb
