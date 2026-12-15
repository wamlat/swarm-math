import Subthree.PathSectionRead

/-! Graph sums with separate losses can be evaluated from the two snapshots and the ordinal loss values. -/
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

def CountChoice.onRows (C : CountChoice R E) (q m i : ℕ) (w : Pair R.Row i)
    (b : Bool) (a : Pos C.lists q i) :=
  C.removal q m b i a w.1 w.2

def CountChoice.orderedSplit (C : CountChoice R E) (j : Bool) (t M : ℝ)
    (h : q ≤ r) (m : ℕ) (T : Set (Fin k → Mark r)) (z : Reading) (i : ℕ) (w : Pair R.Row i) :=
  z.total j t M (R.edgeColour i w) (C.inputScore j t i w)
    (C.onRows q m i w) (tested C.lists h T i w)

def CountChoice.byOrdinal (C : CountChoice R E) (q m i : ℕ) (w : Pair R.Row i)
    (b : Bool) (l : ℕ) :=
  readAt C.lists q (C.removal q m b) l i w

lemma CountChoice.ordered_read (C : CountChoice R E) (j : Bool) (t M : ℝ)
    (h : q ≤ r) (m : ℕ) (T : Set (Fin k → Mark r)) (z : Reading) (i : ℕ) (w : Pair R.Row i) :
    C.orderedSplit j t M h m T z i w = z.total j t M (R.edgeColour i w)
      (C.inputScore j t i w) (C.byOrdinal q m i w)
      (markedChoices (range (snapshot C.lists q i w).size)
        (snapshot C.lists r i w).entry T) :=
  z.reindex j _ t M _ T (ordinal_bij C.lists q i w)
    (fun _ ha => extension_read h ha) (fun b _ ha => (read_before ha (C.removal q m b)).symm)

end Subthree.Run
