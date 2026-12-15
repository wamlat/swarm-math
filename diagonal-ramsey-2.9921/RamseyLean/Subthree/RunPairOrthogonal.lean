import Subthree.RunConditionalRect

/-! All cross moments between the three graph pieces vanish on one common full set, including across colours. -/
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

theorem ThreePieces.conditional_orthogonal (h : R.ThreePieces E F Z) (d : JointSample R) :
    ∀ᵐ u ∂d.ρ, ∀ j k,
      (∫ ω, d.countPart j ω * d.quad k ω ∂d.law E Z u) = 0 ∧
      (∫ ω, d.countPart j ω * d.gauss k ω ∂d.law E Z u) = 0 ∧
      (∫ ω, d.quad j ω * d.gauss k ω ∂d.law E Z u) = 0 := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro k
  obtain ⟨ha,hb,hc⟩ := h.rectangles j k
  have he := d.counts E Z
  have hf := h.quadratics d
  have hg := d.grams E Z
  exact (conditional_rect d.nested he hf ha).and
    ((conditional_rect d.nested he hg hb).and (conditional_rect d.nested hf hg hc))

end Subthree.Run
