import Subthree.LoebSquareFree

/-! Reduction from the quadratic limit to the finite Gaussian correlation inequality for two sums of squares. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
open Compare
variable {Z : Bool → Ω → ℝ} {Q : Ω → Plane}

def SquareCorrelation :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {J : Type} {H : J → Ω → ℝ}, Family ν H →
    ∀ {A B : Type} [Fintype A] [Fintype B] (s : A → J) (t : B → J),
      Lower ν (squares H s) (squares H t)

theorem QuadraticLimit.approx [IsProbabilityMeasure ν] (h : QuadraticLimit ν Z Q)
    (hc : SquareCorrelation) :
    ApproxLower ν (fun ω => (Q ω).1) (fun ω => (Q ω).2) := by
  obtain ⟨D,ht⟩ := h
  apply lower_of_pairs ht
  intro n
  exact (hc (D n).family (D n).s (D n).t).sub_const (D n).a (D n).b

end Subthree.Frob.Loeb
