import Subthree.RunWindowReadings

/-! Read the selected graph sample sum as a function of the joint outcome. -/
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
open ProbabilityTheory Compare
variable {d : JointSample R}
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
variable {C : CountChoice R E} {J : JumpData d E Z}
variable {q k : ℕ} {j : Bool} {M t : ℝ} {B : Set (Fin k → Prefix.Space)}
variable {A : Set d.X}

def JumpData.selection (J : JumpData d E Z) (q : ℕ) (B : Set (Fin k → Prefix.Space)) :=
  every k (J.cover.keep q) ∩ B

lemma JumpData.selection_meas (J : JumpData d E Z) (q : ℕ) (hb : MeasurableSet B) :
    MeasurableSet (J.selection q B) := (every_meas k (J.cover.measurable q)).inter hb

def JumpData.outcome (J : JumpData d E Z) (j : Bool) (t M : ℝ) (q : ℕ)
    (B : Set (Fin k → Prefix.Space)) (z : Reading) :=
  z.window J.paths J.model j t M q (J.cover.keep q) B

lemma JumpData.outcome_meas (J : JumpData d E Z) (j : Bool) (t M : ℝ) (q : ℕ)
    (hb : MeasurableSet B) (z : Reading) : Measurable (J.outcome j t M q B z) :=
  z.window_meas J.paths J.model j t M q (J.cover.measurable q) hb

lemma JumpData.outcome_sample (J : JumpData d E Z) (j : Bool) (t M : ℝ) (q : ℕ)
    (B : Set (Fin k → Prefix.Space)) (z : Reading) (x : Point (Pair R.Row)) :
    J.exactTotal j t M q (J.selection q B) z x =
      J.outcome j t M q B z (d.sample E Z x) := rfl

end Subthree.Run
