import Subthree.RunOrderedReading

/-! A common integrable error bound works for all mark events and readings. Its integral becomes arbitrarily small. -/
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
variable {C : CountChoice R E} {J : JumpData d E Z}
variable {q k : ℕ} {j : Bool} {M t : ℝ} {B : Set (Fin k → Prefix.Space)}

def CountChoice.totalEnvelope (C : CountChoice R E) (J : JumpData d E Z)
    (j : Bool) (M : ℝ) (q k m : ℕ) (x : Point (Pair R.Row)) :=
  M * (C.jumpGap J q k m j x + C.jumpGap J q k m (!j) x)

theorem CountChoice.GraphJumps.total_small (h : C.GraphJumps J) (hs : R.ThreePieces E F Z)
    (j : Bool) (hm : 1 ≤ M) (q k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, Integrable (C.totalEnvelope J j M q k m) (pairLaw R.rowWeights) ∧
      (∫ x, C.totalEnvelope J j M q k m x ∂pairLaw R.rowWeights) ≤ ε := by
  have hp := zero_lt_one.trans_le hm
  have ht : 0 < ε/(2*M) := by positivity
  filter_upwards [h.jump_gap hs q k j ht,h.jump_gap hs q k (!j) ht] with m hu hv
  refine ⟨(hu.1.add hv.1).const_mul M,?_⟩
  simp only [totalEnvelope]
  rw [integral_const_mul,integral_add hu.1 hv.1]
  exact (mul_le_mul_of_nonneg_left (add_le_add hu.2 hv.2) hp.le).trans_eq (by field_simp; ring)

end Subthree.Run
