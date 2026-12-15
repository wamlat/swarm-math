import Subthree.RunWindowSample

/-! Disintegrate the graph report on the prescribed type event, using the original conditional law for every reading. -/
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

def JumpData.prediction (J : JumpData d E Z) (j : Bool) (t M : ℝ) (q : ℕ)
    (A : Set d.X) (B : Set (Fin k → Prefix.Space)) :=
  J.report j t M q (project d.levels ⁻¹' A) (J.selection q B)

def JumpData.FiniteReading (J : JumpData d E Z) (j : Bool) (t M : ℝ) (q : ℕ)
    (B : Set (Fin k → Prefix.Space)) (z : Reading) :=
  Integrable (J.exactTotal j t M q (J.selection q B) z) (pairLaw R.rowWeights)

lemma JumpData.prediction_nn (J : JumpData d E Z) {z : Reading}
    (ha : A ∈ d.C.sets) (hb : MeasurableSet B) (hi : J.FiniteReading j t M q B z)
    (hn : ∀ ω, 0 ≤ J.outcome j t M q B z ω) :
    ENNReal.ofReal (J.prediction j t M q A B z) =
      ∫⁻ u in A, ∫⁻ ω, ENNReal.ofReal (J.outcome j t M q B z ω) ∂d.law E Z u ∂d.ρ :=
  conditional_nn (d.sample_meas E Z) (J.outcome_meas j t M q hb z) hn hi (d.C.meas ha)

lemma JumpData.prediction_real (J : JumpData d E Z) {z : Reading}
    (ha : A ∈ d.C.sets) (hb : MeasurableSet B) (hi : J.FiniteReading j t M q B z) :
    J.prediction j t M q A B z =
      ∫ u in A, ∫ ω, J.outcome j t M q B z ω ∂d.law E Z u ∂d.ρ :=
  (conditional_on (d.sample_meas E Z) (J.outcome_meas j t M q hb z) hi (d.C.meas ha)).symm

end Subthree.Run
