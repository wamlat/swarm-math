import Subthree.CountMarkValue

/-! The signed approximation at a matched position is evaluated inside the longer of the two prefixes. -/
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

def CountChoice.localValue (q m : ℕ) (j : Bool) : R.Positions (Pos C.lists q) :=
  atMark C.lists (le_max_left q (C.data.depth m j))
    (C.data.onMark m j (le_max_right q (C.data.depth m j)))

lemma CountChoice.clipped_test (q m : ℕ) (j : Bool) {b : ℝ} (hb : 0 < b) :
    R.PositionTest (Prefix.lists C.lists q true) (Prefix.lists C.lists q false)
      (fun i l w v => clipValue b (C.localValue q m j i l w v)) :=
  mark_position C.lists (le_max_left q (C.data.depth m j))
    (f := fun z => clipValue b (C.data.onMark m j (le_max_right q (C.data.depth m j)) z))
    hb (fun _ => clip_value_abs hb.le _)

def CountChoice.cutLevel (q k : ℕ) (j : Bool) :=
  R.lostCap (Prefix.lists C.lists q false) j k + 1

lemma CountChoice.cut_pos (q k : ℕ) (j : Bool) : 0 < C.cutLevel q k j :=
  add_pos_of_nonneg_of_pos
    (lost_cap (R := R) (S := Prefix.lists C.lists q false) rfl j k).1 one_pos

end Subthree.Run
