import Subthree.RunWeightedScore

/-! The majorant of the ordered sums converges from the graphs to the sample and is integrable. -/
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

def CountChoice.inputScore (_C : CountChoice R E) (j : Bool) (t : ℝ) :=
  flatten (R.modeScore (R.regularScore E) (.deleted j t))

def JumpData.baseScore (J : JumpData d E Z) (j : Bool) (t : ℝ) (x : Point (Pair R.Row)) :=
  J.model.score (.deleted j t) (d.sample E Z x)

lemma JumpData.score_limit (J : JumpData d E Z) (C : CountChoice R E) (j : Bool) (t : ℝ) :
    Converges (Loeb.draws R.rowWeights) (C.inputScore j t) (J.baseScore j t) :=
  (d.matches E Z J.meas).score (.deleted j t)

lemma CountChoice.GraphJumps.bulk_int (h : C.GraphJumps J)
    (j : Bool) (t M A : ℝ) (q k : ℕ) :
    Integrable (fun x => bulk k (J.lengthAt q x) M A (J.baseScore j t x))
      (pairLaw R.rowWeights) := by
  have hs := R.bulk_square (R.regularScore E) j t M A
    (fun i w => (roots C.lists q i w).card) (root_powers C.lists q) k
  refine Converges.integrable (μ := Loeb.draws R.rowWeights) ?_ hs.first.choose_spec
  filter_upwards [(h.captures q).exact_value,J.score_limit C j t] with x hx hx'
  apply ((((hx'.abs.add_const A).const_add 1).const_mul M).const_mul
    ((J.lengthAt q x:ℝ)^k)).congr'
  filter_upwards [hx] with i hi
  change _ = bulk k (snapshot C.lists q i (x.val i)).size M A _
  rw [hi]
  rfl

end Subthree.Run
