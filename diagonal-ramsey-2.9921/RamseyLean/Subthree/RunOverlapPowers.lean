import Subthree.RunCappedTests

/-! For the actual graph overlaps the unrestricted two-color power test and the two monochromatic tests need no regular tilt. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}

theorem overlap_power (R : Run P) (h : 0 ≤ M) :
    R.FreePower (R.capped (fun i w v =>
      R.overlapScore true i w v + R.overlapScore false i w v) M)
      (tuplePrice s (-log R.d₁) (-log R.d₂) 0) := by
  exact free_power (R.restricted_matches true) (R.restricted_matches false)
    (R.restricted_affords true) (R.restricted_affords false)
    (capped_range _ h) (fun _ _ _ => min_le_right _ _)

theorem red_overlap_power (R : Run P) (h : 0 ≤ M) :
    R.CliquePower true (R.edgeCap true (R.overlapScore true) M)
      (tuplePrice s (-log R.d₁) 0 (P.a/s.w)) := by
  apply red_power (R.constant_matches false) (R.constant_affords false)
    (edgeCap_range _ _ h) (edgeCap_support _ _ _)
  intro i w v
  rw [add_zero]
  exact edgeCap_le _ _ _ i w v

theorem blue_overlap_power (R : Run P) (h : 0 ≤ M) :
    R.CliquePower false (R.edgeCap false (R.overlapScore false) M)
      (tuplePrice s 0 (-log R.d₂) (P.c/s.w)) := by
  apply blue_power (R.constant_matches true) (R.constant_affords true)
    (edgeCap_range _ _ h) (edgeCap_support _ _ _)
  intro i w v
  rw [zero_add]
  exact edgeCap_le _ _ _ i w v

end Subthree.Run
