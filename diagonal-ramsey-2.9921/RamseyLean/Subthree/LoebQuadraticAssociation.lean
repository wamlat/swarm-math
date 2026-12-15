import Subthree.LoebGaussianDet

/-! Association of Gaussian sums of squares and of the limits of such pairs, without any correlation hypothesis. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
open Compare
variable {Z : Bool → Ω → ℝ} {Q : Ω → Plane}

theorem associated_squares [IsProbabilityMeasure ν] {J A B : Type} [Fintype A] [Fintype B]
    {H : J → Ω → ℝ} (h : Family ν H) (s : A → J) (t : B → J) (a b : ℝ) :
    Compare.Associated (ν.map fun ω => (squares H s ω - a,squares H t ω - b)) := by
  apply ((square_correlation h s t).sub_const a b).associated
  · exact (Finset.measurable_sum _ fun i _ => (h.meas (s i)).pow_const _).sub measurable_const
  · exact (Finset.measurable_sum _ fun i _ => (h.meas (t i)).pow_const _).sub measurable_const

theorem QuadraticLimit.associated [IsProbabilityMeasure ν] (h : QuadraticLimit ν Z Q)
    (hq : Measurable Q) : Compare.Associated (ν.map Q) :=
  (h.approx square_correlation).associated hq.fst hq.snd

end Subthree.Frob.Loeb
