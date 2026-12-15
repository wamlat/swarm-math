import Subthree.RetainApproximation

/-! Each positive piece is asymptotically equal to the original overlap multiplied on the right by its projection. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

def RightAt (E : Projector R.Row) (j : Bool) (L : Filter ℕ) : Prop :=
  Tendsto (fun i => ‖(R.part E j).rep.val i - (R.overlap j).rep.val i * E.P i‖) L (𝓝 0)

lemma keep_right (E : Projector R.Row) (j : Bool)
    (h : (R.part E j).elem = E.right R.Row (R.overlap j).elem) :
    Retain (R.RightAt E j) := by
  apply Retain.limit
  rw [RowOp.elem,RowOp.elem,Projector.right,Maps.lift_image,image_eq] at h
  simp only [dist_eq_norm_sub] at h
  exact h

variable {R} {E F Z : Projector R.Row}

lemma ThreePieces.keep_right (h : R.ThreePieces E F Z) (j : Bool) :
    Retain (fun L => R.RightAt E j L ∧ R.RightAt F j L ∧ R.RightAt Z j L) :=
  (R.keep_right E j (h.2 j).first_right).and
    ((R.keep_right F j (h.2 j).second_right).and (R.keep_right Z j (h.2 j).rest))

lemma ThreePieces.keep_rectangles (h : R.ThreePieces E F Z) (j k : Bool) :
    Retain (fun L => RectAt (R := R) (R.part E j) (R.part F k) L ∧
      RectAt (R := R) (R.part E j) (R.part Z k) L ∧
      RectAt (R := R) (R.part F j) (R.part Z k) L) := by
  obtain ⟨ha,hb,hc⟩ := h.rectangles j k
  exact ha.keep.and (hb.keep.and hc.keep)

end Subthree.Run
