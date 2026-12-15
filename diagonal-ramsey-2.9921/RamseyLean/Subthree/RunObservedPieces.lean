import Subthree.RunOutcomePlain

/-! Both projected Gram entries are observed on one draw of the row pair. -/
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
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {a : Ramsey.Model Ω Y} {out : Point (Pair R.Row) → Ω}
variable {φ : Ω → Outcome} {b : Bool → Y → ℝ}
variable {E F Z : Projector R.Row}

def side (R : Run P) (Z : Projector R.Row) : Side R.rowWeights R.Row Bool where
  X i w j := R.pieceVectors Z j i w
  moments j := R.piece_moments j Z

def readPiece (R : Run P) (Z : Projector R.Row) (j : Bool) :=
  Loeb.single (R.side Z) (R.side Z) j

lemma readPiece_eq (R : Run P) (Z : Projector R.Row) (j : Bool) :
    R.readPiece Z j = flatten (R.kernel (R.part Z j)) := by
  funext i w
  rw [flatten,← R.piece_gram]
  rfl

def pairProduct (R : Run P) (Z : Projector R.Row) (i : ℕ) (w : Pair R.Row i) :=
  R.readPiece Z true i w * R.readPiece Z false i w

lemma pair_square (R : Run P) (Z : Projector R.Row) :
    Square (draws R.rowWeights) (R.pairProduct Z) := by
  have he : R.pairProduct Z = Loeb.entries (R.side Z) (R.side Z) := by
    funext i w
    rw [Loeb.entries,Side.entry,Fintype.prod_bool]
    rfl
  rw [he]
  exact entries_square _ _

end Subthree.Run
