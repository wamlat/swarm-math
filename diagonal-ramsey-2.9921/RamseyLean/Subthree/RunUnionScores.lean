import Subthree.LoebVanishingMean

/-! Compare the score using an actual union of deletion sets with the score using the sum of single-position losses. -/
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
variable {A : Set (Point (Pair R.Row))}
variable {r : ℕ} {h : q ≤ r} {T : Set (Fin k → Mark r)} {z : Reading}

def CountChoice.actual (C : CountChoice R E) (j : Bool) (t : ℝ)
    (q m i : ℕ) (w : Pair R.Row i) (a : Fin k → Pos C.lists q i) :=
  R.maskedScore j t i (R.deleteAt (C.sideList q false) m i a) w.1 w.2

def CountChoice.errAt (C : CountChoice R E) (j : Bool) (q m k : ℕ) :=
  R.unionError (C.sideList q true) (C.sideList q false) j m k

lemma CountChoice.split_eq (C : CountChoice R E) (j : Bool) (t : ℝ)
    (q m i : ℕ) (w : Pair R.Row i) (a : Fin k → Pos C.lists q i) :
    choiceScore j t (C.inputScore j t i w) (C.onRows q m i w) a =
      R.splitScore (C.sideList q false) j m i a w +
        t * R.splitScore (C.sideList q false) (!j) m i a w := by
  change choiceScore _ _ (R.overlapScore j i w.1 w.2 + t * R.overlapScore (!j) i w.1 w.2) _ _ = _
  simp only [choiceScore,splitScore,onRows,removal,sum_add_distrib,← mul_sum]
  ring

lemma CountChoice.actual_gap (C : CountChoice R E) (j : Bool) (t : ℝ)
    (q m k : ℕ) :
    ∀ᶠ i in U, ∀ (w : Pair R.Row i) (a : Fin k → Pos C.lists q i),
      (∀ l, a l ∈ roots C.lists q i w) → Function.Injective a →
      |C.actual j t q m i w a - choiceScore j t (C.inputScore j t i w) (C.onRows q m i w) a| ≤
      C.errAt j q m k i w + |t| * C.errAt (!j) q m k i w := by
  have hu b := R.union_roots (C.sideList q true) (C.sideList q false) b m k (order C.lists q)
  filter_upwards [hu j,hu (!j)] with i hi hj w a ha he
  rw [C.split_eq,actual,maskedScore,add_sub_add_comm,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (hi w a he ha) (mul_le_mul_of_nonneg_left (hj w a he ha) (abs_nonneg _))

end Subthree.Run
