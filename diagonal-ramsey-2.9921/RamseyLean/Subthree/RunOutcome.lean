import Subthree.RunLoebSquare

/-! A common standard Borel outcome for the two raw scores, both regular scores and the colour. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {a : Ramsey.Model Ω Y} {out : Point (Pair R.Row) → Ω}

abbrev Outcome := Bool × (Bool → ℝ) × (Bool → ℝ)

def outcome (R : Run P) (G : Bool → R.Scores) (x : Point (Pair R.Row)) : Outcome :=
  (label R.edgeColour x,fun j => Loeb.value (flatten (R.overlapScore j)) x,
    fun j => Loeb.value (flatten (G j)) x)

def ControlledScores (R : Run P) (G : Bool → R.Scores) :=
  ∀ j, Square (draws R.rowWeights) (flatten (G j))

lemma outcome_meas (h : R.ControlledScores G) :
    AEMeasurable (R.outcome G) (pairLaw R.rowWeights) := by
  have hc : Measurable (label R.edgeColour) := label_meas _ id
  unfold outcome
  apply AEMeasurable.prodMk hc.aemeasurable
  apply AEMeasurable.prodMk
  · exact AEMeasurable.of_eval fun j => (R.overlap_square j).converges.meas.aemeasurable
  · exact AEMeasurable.of_eval fun j => (h j).converges.meas.aemeasurable

lemma regular_controlled (R : Run P) (E : Projector R.Row) :
    R.ControlledScores (R.regularScore E) := R.regular_score_square E

end Subthree.Run
