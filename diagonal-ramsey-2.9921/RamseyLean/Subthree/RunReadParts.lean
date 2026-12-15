import Subthree.RunRegularAssociation

/-! Read the count and quadratic kernels from the common score observation by exact subtraction. -/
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

def JointSample.countPart (d : JointSample R) (j : Bool) (ω : d.Ω) :=
  ω.1.2.1 j - ω.1.2.2 j

theorem JointSample.counts (d : JointSample R) (E Z : Projector R.Row) :
    Reads (R.side E) (R.side E) (d.sample E Z) d.countPart := by
  refine ⟨d.sample_meas E Z,fun j => ⟨?_,?_⟩⟩
  · exact ((measurable_pi_apply j).comp measurable_fst.snd.fst).sub
      ((measurable_pi_apply j).comp measurable_fst.snd.snd)
  filter_upwards [(R.overlap_square j).converges,(R.regular_controlled E j).converges]
    with x ht hr
  refine (ht.sub hr).congr' (Eventually.of_forall fun i => ?_)
  change R.overlapScore j i _ _ - R.regularScore E j i _ _ = R.readPiece E j i (x.val i)
  rw [R.readPiece_eq]
  exact sub_eq_of_eq_add (R.regular_split E j i _ _).symm

theorem ThreePieces.quadratics (h : R.ThreePieces E F Z) (d : JointSample R) :
    Reads (R.side F) (R.side F) (d.sample E Z) d.quad := by
  refine ⟨d.sample_meas E Z,fun j => ⟨d.quad_meas j,?_⟩⟩
  filter_upwards [(R.regular_controlled E j).converges,((d.grams E Z).2 j).2]
    with x hr hg
  refine (hr.sub hg).congr' (Eventually.of_forall fun i => ?_)
  change R.regularScore E j i (x.val i).1 (x.val i).2 - R.readPiece Z j i (x.val i) =
    R.readPiece F j i (x.val i)
  rw [R.readPiece_eq,R.readPiece_eq]
  apply sub_eq_of_eq_add
  rw [regularScore,flatten,flatten,kernel,kernel,kernel,regular_parts h,decode_add]

end Subthree.Run
