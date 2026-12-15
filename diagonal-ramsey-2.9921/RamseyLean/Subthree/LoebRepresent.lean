import Subthree.LoebEntries

/-! The rectangle integrals for the conditional moment identification follow from sample convergence. -/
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
open scoped RealInnerProductSpace
variable {ι κ : Type} [Countable ι] [Countable κ]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem represents (T : TestArray μ) (hf : Measurable f)
    (h : Converges (draws μ) (entries T.X T.Y) (fun x => f (Y x))) :
    Represents T Y f := by
  have hb := entries_square T.X T.Y
  refine ⟨hf,h.integrable hb.first.choose_spec,?_⟩
  intro E F
  apply (h.on_event hb (box E F)).congr'
  exact Eventually.of_forall (entries_mask T.X T.Y E F)

def observed (T : ι → TestArray μ) (x : Point (Pair W)) (i : ι) :=
  value (entries (T i).X (T i).Y) x

theorem observed_meas (T : ι → TestArray μ) :
    AEMeasurable (observed T) (pairLaw μ) :=
  AEMeasurable.of_eval fun i => (entries_square (T i).X (T i).Y).converges.meas.aemeasurable

omit [Countable ι] in
theorem observed_represents (T : ι → TestArray μ) (i : ι) :
    Represents (T i) (observed T) (fun ω => ω i) :=
  represents _ (measurable_pi_apply i) (entries_square (T i).X (T i).Y).converges

end Subthree.Frob.Loeb
