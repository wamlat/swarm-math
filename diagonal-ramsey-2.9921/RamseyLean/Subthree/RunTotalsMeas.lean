import Subthree.RunLossRead

/-! Both families of ordered tests are measurable up to a null set for the common graph sample. -/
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

lemma CountChoice.totals_meas (C : CountChoice R E) (J : JumpData d E Z) (j : Bool)
    (t M : ℝ) (q m : ℕ) (hb : MeasurableSet B) (z : Reading) :
    AEMeasurable (C.totals J j t M q m B z) (pairLaw R.rowWeights) :=
  J.records_meas j t M q hb _ (C.lossAt_meas q m) z

lemma JumpData.exact_meas (J : JumpData d E Z) (j : Bool) (t M : ℝ) (q : ℕ)
    (hb : MeasurableSet B) (z : Reading) :
    AEMeasurable (J.exactTotal j t M q B z) (pairLaw R.rowWeights) :=
  J.records_meas j t M q hb J.jumpAt (fun b l =>
    ((J.meas b).comp (J.paths.track_meas l)).comp_aemeasurable (d.sample_meas E Z)) z

end Subthree.Run
