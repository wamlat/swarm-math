import Subthree.RunObservedPieces

/-! Reindex the projected row factors in the graph frame and identify their pairing. -/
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

def frameVector (R : Run P) (Z : Projector R.Row) (j : Bool) (i : ℕ)
    (v u : Fin (R.x i).count) :=
  R.pieceVectors Z j i ((R.x i).rows v) ((R.x i).rows u) ()

def frameFactors (R : Run P) (G : Bool → R.Scores) (Z : Projector R.Row) (i : ℕ) :
    Ramsey.Factors (R.graph G i) where
  d := (R.x i).count
  e := (R.x i).count
  a := R.frameVector Z true i
  b := R.frameVector Z false i

lemma frame_inner (R : Run P) (Z : Projector R.Row) (j : Bool) (i : ℕ)
    (v w : Fin (R.x i).count) :
    (∑ u, R.frameVector Z j i v u * R.frameVector Z j i w u) =
      R.readPiece Z j i ((R.x i).rows v,(R.x i).rows w) := by
  unfold readPiece Loeb.single
  rw [Tensor.entries]
  exact (R.x i).rows.sum_comp (fun y => R.pieceVectors Z j i ((R.x i).rows v) y () *
    R.pieceVectors Z j i ((R.x i).rows w) y ())

lemma frame_pair (R : Run P) (G : Bool → R.Scores) (Z : Projector R.Row) (i : ℕ) :
    (R.frameFactors G Z i).pair = (draws R.rowWeights i).mean (R.pairProduct Z i) := by
  rw [show (draws R.rowWeights i).mean (R.pairProduct Z i) =
    (R.rowWeights i).avg (fun v w => R.pairProduct Z i (v,w)) from
      Wick.squared_mean (R.rowWeights i) (fun v w => R.pairProduct Z i (v,w))]
  unfold Ramsey.Factors.pair Weights.avg
  refine Fintype.sum_equiv (R.x i).rows _ _ fun v => ?_
  refine Fintype.sum_equiv (R.x i).rows _ _ fun w => ?_
  simp only [mul_assoc,pairProduct]
  rw [← R.frame_inner Z true i v w,← R.frame_inner Z false i v w]
  rfl

end Subthree.Run
