import Subthree.RunPredictionAmounts

/-! The signed graph report vanishes after disintegration and point removal on almost every fibre. -/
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

theorem JumpData.prediction_center (J : JumpData d E Z)
    (hs : R.ThreePieces E F Z) (hr : J.Removes) (j : Bool) (t : Ramsey.Ratio)
    (ha : A ∈ d.C.sets) (hb : MeasurableSet B)
    (hi : J.FiniteReading j t.val M q B .linear) :
    J.prediction j t.val M q A B .linear = 0 := by
  rw [J.prediction_real ha hb hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae J.law,
    ae_restrict_of_ae (hs.ordered_center d J.meas j t.val),
    ae_restrict_of_ae (hr j t k q)] with u hp hc he
  exact Reading.linear_zero hp (J.cover.measurable q) hb hc he M

end Subthree.Run
