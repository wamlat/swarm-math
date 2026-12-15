import Subthree.RunJointMarks

/-! Unmasked tests, covariance, pricing, conditioning and the passage to one subsequence require no extra fields. -/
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
open Compare
variable {d : JointSample R}

variable {l : Marks d}

def Marks.Complete.data (h : l.Complete E Z) : R.LimitData (R.regularScore E) where
  X := d.X
  Ω := d.Ω
  Y := l.Y
  C := d.C
  ρ := d.ρ
  prob := inferInstance
  p := d.law E Z
  measurable := (d.law E Z).measurable
  probability := Eventually.of_forall fun _ => inferInstance
  Λ := l.Λ
  sig := l.sig
  a := l.model
  w := l.w
  W := l.W
  prices := d.prices _
  off := l.off
  plain := d.plain E Z l.meas
  marked := (Classical.choice h.tests).marked R.deletions (d.prices _)
  z := d.cov E Z
  gram := R.frameFactors (R.regularScore E) Z
  integrable := (d.covariance E Z).1
  covariance := (d.covariance E Z).2
  spectra := h.spectra
  association := h.association
  noise := h.noise

theorem ThreePieces.limit_of_marks (h : R.ThreePieces E F Z) (hl : l.Complete E Z) :
    R.HasLimit := h.hasLimit ⟨hl.data⟩

theorem hasLimit_of_marks (R : Run P)
    (h : ∀ E F Z, R.ThreePieces E F Z → ∃ (d : JointSample R) (l : Marks d), l.Complete E Z) :
    R.HasLimit := by
  obtain ⟨E,F,Z,hs⟩ := R.three_pieces
  obtain ⟨_,_,hl⟩ := h _ _ _ hs
  exact hs.limit_of_marks hl

end Subthree.Run
