import Subthree.PrefixRootGap

/-! The finite loss at a fixed deletion threshold and the approximation from the local mark both have specified limits at every active ordinal. -/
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

abbrev JumpData.lengthAt (J : JumpData d E Z) (q : ℕ) :=
  extent (d.sample E Z) J.paths.data q

def JumpData.pathAt (J : JumpData d E Z) (x : Point (Pair R.Row)) (l : ℕ) :=
  J.paths.track l (d.sample E Z x)

def CountChoice.lossAt (C : CountChoice R E) (q k : ℕ) (j : Bool) :=
  fieldLimit C.lists q (C.removal q k j)

lemma CountChoice.follows_loss (C : CountChoice R E) (J : JumpData d E Z)
    (q k : ℕ) (j : Bool) :
    Follows C.lists q (C.removal q k j) (J.lengthAt q) (C.lossAt q k j) := by
  obtain ⟨hm,h⟩ := lost_cap (R := R) (S := C.sideList q false) rfl j k
  exact follows_bounded hm h _

lemma CountChoice.GraphJumps.follows_local (h : C.GraphJumps J) (q m : ℕ) (j : Bool) :
    Follows C.lists q (C.localValue q m j) (J.lengthAt q)
      (fun x l => C.data.value m j (J.pathAt x l)) :=
  h.captures.mark_field (le_max_left q (C.data.depth m j))
    (C.data.onMark m j (le_max_right q (C.data.depth m j)))

end Subthree.Run
