import Subthree.RunRegularTilts

/-! All three unmasked prices, uniformly on rectangles, under the common split. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
variable {E F Z : Projector R.Row} {M : ℝ}

theorem ThreePieces.prices (h : R.ThreePieces E F Z) (hm : 1 ≤ M) :
    R.PlainAt (R.regularScore E) .both M R.jointPrice U ∧
    ∀ (j : Bool) (r : Ramsey.Ratio),
      R.PlainAt (R.regularScore E) (.single j r.val) M
        (exp (weightPrice s j * Regular.cost (R.limitingDen j) r.val)) U ∧
      R.PlainAt (R.regularScore E) (.mixed j r.val) M
        (R.edgePrice j * exp (weightPrice s (!j) * Regular.cost (R.limitingDen (!j)) r.val)) U :=
  ⟨both_plain _ hm,fun j r =>
    ⟨(h.regular_tilts j r).single hm,Tilt.mixed j (h.regular_tilts (!j) r) hm⟩⟩

theorem ThreePieces.hasLimit (h : R.ThreePieces E F Z)
    (d : Nonempty (R.LimitData (R.regularScore E))) : R.HasLimit :=
  ⟨_,h.regular_tilts,d⟩

theorem hasLimit_of_split (R : Run P)
    (d : ∀ E F Z, R.ThreePieces E F Z → Nonempty (R.LimitData (R.regularScore E))) :
    R.HasLimit := by
  obtain ⟨E,F,Z,h⟩ := R.three_pieces
  exact h.hasLimit (d E F Z h)

end Subthree.Run
