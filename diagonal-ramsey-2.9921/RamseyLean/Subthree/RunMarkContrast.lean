import Subthree.RunMarkLoss

/-! The test comparing the score removed at a fixed threshold and the clipped local prediction is admissible, with a bound independent of the prediction index. -/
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
open Labels
variable {A : ℕ → Type} [∀ i, Fintype (A i)] {T S : Lists R.Row A R.pwr}
  {b : Bool → Prefix.Space → ℝ} {j : Bool}
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}
variable {X Y : ℕ → R.Positions A} {H : R.Positions A}
variable {B : Prefix.Input R.rowWeights R.pwr} {q t : ℕ}
variable (C : CountChoice R E)

abbrev CountChoice.sideList (q : ℕ) (j : Bool) := Prefix.lists C.lists q j
abbrev CountChoice.Amount (q : ℕ) := R.Positions (Pos C.lists q)

def CountChoice.removal (q k : ℕ) (j : Bool) : C.Amount q :=
  R.lost (C.sideList q false) j k

def CountChoice.difference (q k m : ℕ) (j : Bool) : C.Amount q :=
  fun i => clipDiff (C.cutLevel q k j) (C.removal q k j i) (C.localValue q m j i)

lemma CountChoice.difference_test (q k m : ℕ) (j : Bool) :
    R.PositionTest (C.sideList q true) (C.sideList q false) (C.difference q k m j) :=
  (position_lost _ (R := R) (S := C.sideList q false) rfl j k).sub
    (C.clipped_test q m j (C.cut_pos q k j))

lemma CountChoice.removal_bound (q k : ℕ) (j : Bool) :
    ∀ᶠ i in U, ∀ l w v, |C.removal q k j i l w v| + 1 ≤ C.cutLevel q k j := by
  filter_upwards [(lost_cap (R := R) (S := C.sideList q false) rfl j k).2] with i hi
  exact fun _ _ _ => add_le_add_left (hi _ _ _) _

lemma CountChoice.difference_bound (q k : ℕ) (j : Bool) :
    ∀ᶠ i in U, ∀ m l w v, |C.difference q k m j i l w v| ≤ 2 * C.cutLevel q k j := by
  filter_upwards [C.removal_bound q k j] with i hi
  intro m l w v
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add ((le_add_of_nonneg_right zero_le_one).trans
    (hi l w v)) (clip_value_abs (C.cut_pos q k j).le _))

end Subthree.Run
