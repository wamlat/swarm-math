import Subthree.RunConditionalPair

/-! Extend the common score and Gram sample by any other countable or standard Borel graph observations. -/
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
variable {E F Z : Projector R.Row}

structure JointSample (R : Run P) where
  levels : ℕ → Level R.Row
  nested : Monotone levels
  A : Type
  [meas : MeasurableSpace A]
  [std : StandardBorelSpace A]
  [inh : Nonempty A]
  extra : Point (Pair R.Row) → A
  read : AEMeasurable extra (pairLaw R.rowWeights)

attribute [instance] JointSample.meas JointSample.std JointSample.inh

variable (d : JointSample R)

abbrev JointSample.Ω := Outcome × (Bool → ℝ) × d.A
abbrev JointSample.X := Types d.levels
abbrev JointSample.C := codes d.nested
abbrev JointSample.ρ := typesLaw R.rowWeights d.levels

def JointSample.sample (E Z : Projector R.Row) (x : Point (Pair R.Row)) : d.Ω :=
  (R.outcome (R.regularScore E) x,coordinates (R.side Z) (R.side Z) x,d.extra x)

lemma JointSample.sample_meas (E Z : Projector R.Row) :
    AEMeasurable (d.sample E Z) (pairLaw R.rowWeights) := by
  exact (outcome_meas (R.regular_controlled E)).prodMk
    ((coordinates_meas (R.side Z) (R.side Z)).prodMk d.read)

abbrev JointSample.law (E Z : Projector R.Row) :=
  Loeb.kernel R.rowWeights d.levels (d.sample E Z)

def JointSample.gauss (j : Bool) (ω : d.Ω) := ω.2.1 j

theorem JointSample.grams (E Z : Projector R.Row) :
    Reads (R.side Z) (R.side Z) (d.sample E Z) d.gauss := by
  refine ⟨d.sample_meas E Z,fun j => ⟨?_,(single_square (R.side Z) (R.side Z) j).converges⟩⟩
  exact (measurable_pi_apply j).comp measurable_snd.fst

end Subthree.Run
