import Subthree.RetainProjections

/-! One subsequence for both colours, all approximation accuracies and all uniform tests. Additional countably controlled requirements can be imposed at the same time. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

structure SplitAt (E F Z : Projector R.Row) (L : Filter ℕ) : Prop where
  right : ∀ j, R.RightAt E j L ∧ R.RightAt F j L ∧ R.RightAt Z j L
  signs : ∀ j, R.SignAt j L
  orthogonal : ∀ j, R.CountsAt (R.part E.complement j) L ∧ R.SquaresAt (R.part F.complement j) L
  remainder : ∀ j, R.CountsAt (R.part Z j) L ∧ R.SquaresAt (R.part Z j) L
  rectangles : ∀ j k, RectAt (R := R) (R.part E j) (R.part F k) L ∧
    RectAt (R := R) (R.part E j) (R.part Z k) L ∧
    RectAt (R := R) (R.part F j) (R.part Z k) L
  accuracy : ∀ m, R.AccurateAt E F (Ultra.allowance m) L

variable {R} {E F Z : Projector R.Row}

theorem ThreePieces.keep (h : R.ThreePieces E F Z) : Retain (R.SplitAt E F Z) := by
  have hr := Retain.all fun j => h.keep_right j
  have hs := Retain.all fun j => R.keep_sign j
  have ho := Retain.all fun j => (h.orthogonal j).1.keep.and (h.orthogonal j).2.keep
  have hg := Retain.all fun j => (h.remainder j).1.keep.and (h.remainder j).2.keep
  have hb := Retain.all fun j => Retain.all fun k => h.keep_rectangles j k
  have ha := Retain.all fun m => h.keep_approx (Ultra.allowance_pos m)
  apply ((hr.and hs).and ((ho.and hg).and (hb.and ha))).mono
  rintro L ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩
  exact ⟨a,b,c,d,e,f⟩

theorem ThreePieces.subsequence (h : R.ThreePieces E F Z) {T : Filter ℕ → Prop}
    (ht : Retain T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ R.SplitAt E F Z (Filter.map φ atTop) ∧ T (Filter.map φ atTop) :=
  (h.keep.and ht).extract

theorem common_subsequence (R : Run P) :
    ∃ (E F Z : Projector R.Row) (φ : ℕ → ℕ), R.ThreePieces E F Z ∧ StrictMono φ ∧
      R.SplitAt E F Z (Filter.map φ atTop) := by
  obtain ⟨E,F,Z,h⟩ := R.three_pieces
  obtain ⟨φ,hφ,hg⟩ := h.keep.extract
  exact ⟨E,F,Z,φ,h,hφ,hg⟩

end Subthree.Run
