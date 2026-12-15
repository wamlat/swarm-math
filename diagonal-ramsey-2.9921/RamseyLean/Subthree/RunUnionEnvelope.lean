import Subthree.RunUnionBound

/-! Any selection with at most a power of the active count is controlled by the same function of bounded second moment. -/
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

def CountChoice.majorant (C : CountChoice R E) (j : Bool) (t M : ℝ) (q m k i : ℕ)
    (w : Pair R.Row i) :=
  bulk k (active C.lists q i w).card M (C.maskCap t q m k) (C.inputScore j t i w)

lemma CountChoice.majorant_square (C : CountChoice R E) (j : Bool) (t M : ℝ) (q m k : ℕ) :
    Square (Loeb.draws R.rowWeights) (C.majorant j t M q m k) :=
  R.bulk_square (R.regularScore E) j t M _ (fun i w => (active C.lists q i w).card)
    (active_powers C.lists q) k

lemma CountChoice.selection_bound (C : CountChoice R E) (j : Bool) (t : ℝ)
    (hm : 1 ≤ M) (q m k : ℕ) :
    ∀ᶠ i in U, ∀ (w : Pair R.Row i) (z : Reading) (S : Finset (Fin k → Pos C.lists q i)),
      S.card ≤ (active C.lists q i w).card^k →
        |∑ a ∈ S, C.pay j t M q m z i w a| ≤ C.majorant j t M q m k i w := by
  filter_upwards [C.actual_bound j t q m k] with i hi w z S hs
  exact z.sum_bound j _ hm _ _ (C.maskCap_nn t q m k) S hs _ (fun a _ => hi w a)

lemma CountChoice.union_bound (C : CountChoice R E) (j : Bool) (t : ℝ)
    (hm : 1 ≤ M) (h : q ≤ r) (m : ℕ) (T : Set (Fin k → Mark r)) :
    ∀ᶠ i in U, ∀ (w : Pair R.Row i) (z : Reading),
      |C.orderedUnion j t M h m T z i w| ≤ C.majorant j t M q m k i w := by
  filter_upwards [C.selection_bound j t hm q m k] with i hi w z
  exact hi w z _ ((card_filter_le _ _).trans ((choices_bound _ _).trans
    (Nat.pow_le_pow_left (card_le_card (roots_sub C.lists q i w)) k)))

end Subthree.Run
