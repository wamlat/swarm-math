import Subthree.RunReadingPair

/-! The joint outcome and the losses at every ordinal suffice to measure all three statistics on the original row sample. -/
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

lemma JumpData.records_meas (J : JumpData d E Z) (j : Bool) (t M : ℝ) (q : ℕ)
    (hb : MeasurableSet B) (v : Bool → Point (Pair R.Row) → ℕ → ℝ)
    (hv : ∀ j l, AEMeasurable (fun x => v j x l) (pairLaw R.rowWeights)) (z : Reading) :
    AEMeasurable (J.records j t M q B v z) (pairLaw R.rowWeights) :=
  z.ae_total j t M q J.paths hb J.model.colourMeas (J.model.score_meas (.deleted j t))
    (d.sample_meas E Z) (L := v) hv

end Subthree.Run
