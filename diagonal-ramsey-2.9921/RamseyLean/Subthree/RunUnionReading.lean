import Subthree.RunUnionScores

/-! A common error estimate for all three readings of the graph after simultaneous deletion. -/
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

def CountChoice.pay (C : CountChoice R E) (j : Bool) (t M : ℝ)
    (q m : ℕ) (z : Reading) (i : ℕ) (w : Pair R.Row i) (a : Fin k → Pos C.lists q i) :=
  z.eval j M (R.edgeColour i w) (C.actual j t q m i w a)

def CountChoice.orderedUnion (C : CountChoice R E) (j : Bool) (t M : ℝ)
    (h : q ≤ r) (m : ℕ) (T : Set (Fin k → Mark r)) (z : Reading) (i : ℕ) (w : Pair R.Row i) :=
  ∑ a ∈ tested C.lists h T i w, C.pay j t M q m z i w a

lemma CountChoice.union_gap (C : CountChoice R E)
    (j : Bool) (t : ℝ) (hm : 1 ≤ M) (h : q ≤ r) (m : ℕ) (T : Set (Fin k → Mark r)) (z : Reading) :
    ∀ᶠ i in U, ∀ w,
      |C.orderedUnion j t M h m T z i w - C.orderedSplit j t M h m T z i w| ≤
        ((snapshot C.lists q i w).size:ℝ)^k *
          (M * (C.errAt j q m k i w + |t| * C.errAt (!j) q m k i w)) := by
  filter_upwards [C.actual_gap j t q m k] with i hi w
  have hp := zero_lt_one.trans_le hm
  have hn (b : Bool) : 0 ≤ C.errAt b q m k i w := R.unionError_nn _ _ _ _ _ _ _
  rw [orderedUnion,orderedSplit,Reading.total,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hb (a) (ha : a ∈ tested C.lists h T i w) :=
    (z.lip hm j (R.edgeColour i w) (C.actual j t q m i w a) _).trans
      (mul_le_mul_of_nonneg_left (hi w a (mem_markedChoices.mp ha).1.1
        (mem_markedChoices.mp ha).1.2) hp.le)
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _
    (mul_nonneg hp.le (add_nonneg (hn j) (mul_nonneg (abs_nonneg _) (hn (!j)))))
  have hh : (tested C.lists h T i w).card ≤ (snapshot C.lists q i w).size ^ k :=
    (card_filter_le _ _).trans (choices_bound _ _)
  exact_mod_cast hh

end Subthree.Run
