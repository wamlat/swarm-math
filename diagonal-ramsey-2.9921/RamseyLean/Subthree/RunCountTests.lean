import Subthree.RunCountPiece

/-! One partition for the two list pieces. The entire complementary
operator is invisible to list counts and has vanishing pairing on
rectangles with the list part of either colour. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}

namespace CountPiece
variable {E : Projector R.Row} (h : R.CountPiece E)
include h

lemma member (j : Bool) :
    (R.part E j).elem ∈ Generator.generated R.listRows := by
  rw [h.exact_projection]
  exact Generator.target_mem _ _

lemma orthogonal (j : Bool) :
    (R.part E.complement j).elem ∈ (Generator.generated R.listRows)ᗮ :=
  (R.overlap_positive j).complement_orthogonal E (h.exact_projection j)

theorem predictions (Q : Frob.Partition R.Row R.pwr) {ε : ℝ} (he : 0 < ε) :
    ∃ T : Frob.Partition R.Row R.pwr, T.Finer Q ∧
      ∀ j : Bool, ∃ y ∈ Submodule.span ℝ (Padded.terms R.rowWeights R.slotIndex T),
        dist (R.part E j).elem y < ε :=
  Padded.common_counts R.pwr_limit Q (fun j => (R.part E j).elem) h.member he

theorem rectangles (j k : Bool) :
    RectSmall (R.part E j).rep (R.part E.complement k).rep := by
  apply rect_small
  intro s t
  have hr : Generator.Restricts R.listRows := Padded.restricts
  exact (Submodule.mem_orthogonal _ _).mp (h.orthogonal k) _ (hr.invariant s t (h.member j))

theorem complement_test (j : Bool) {X Y : Generator R.Row R.slotIndex R.pwr}
    (hx : X ∈ R.listRows) (hy : Y ∈ R.listRows) :
    ⟪image (X.pair Y),(R.part E.complement j).elem⟫ = 0 := by
  unfold part
  rw [RowOp.Positive.complement_elem]
  exact RowOp.Positive.complementary_test (h.exact_projection j) hx hy

end CountPiece
end Subthree.Run
