import Subthree.RunHitDominated

/-! The regular score has zero limiting pairing with all admissible position tests. -/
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

lemma hit_regular (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights)
    (E : Projector R.Row) (j : Bool) :
    R.HitSquare T S (fun _ i _ => R.regularScore E j i) := by
  have hc : Square (draws R.rowWeights) (fun i w => R.readPiece E j i w ^ 2) := by
    simp only [sq,readPiece]
    exact mixed_square _ _ _ _ _ _
  have he : (fun (_ : ℕ) i (_ : A i) => R.regularScore E j i) =
      (fun (_ : ℕ) i (_ : A i) w v =>
        R.overlapScore j i w v - R.readPiece E j i (w,v)) := by
    funext k i l w v
    rw [R.readPiece_eq,flatten,← R.regular_split E j i w v]
    exact (add_sub_cancel_left _ _).symm
  rw [he]
  exact HitSquare.sub (X := fun _ i _ => R.overlapScore j i)
    (Y := fun _ i _ w v => R.readPiece E j i (w,v))
    (HitSquare.dominated h g (R.overlap_fourth j) (Eventually.of_forall fun _ _ _ _ => le_rfl))
    (HitSquare.dominated h g hc (Eventually.of_forall fun _ _ _ _ => le_rfl))

theorem ThreePieces.regular_null (hs : R.ThreePieces E F Z)
    (h : T.μ = R.rowWeights) (g : S.μ = R.rowWeights) (j : Bool) :
    R.NullHits T S (fun i _ => R.regularScore E j i) :=
  NullHits.of_weak (hs.regular_weak h g j) (hit_regular h g E j)

end Subthree.Run
