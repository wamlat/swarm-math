import Subthree.RunRealizedPrices

/-! Free rectangles for both factors, for either single factor and for the original overlaps. -/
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
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}


theorem Realizes.free (ha : R.Realizes true S b) (hb : R.Realizes false T c) (hm : 1 ≤ M) :
    R.RectangleBound (R.hitScore none (fun i w v => S i w v + T i w v) M)
      (tuplePrice s b c 0) := by
  obtain ⟨A,hA,hb'⟩ := ha
  obtain ⟨B,hB,hc'⟩ := hb
  exact (free_power hA hB hb' hc' (capped_range _ (zero_le_one.trans hm))
    (fun _ _ _ => min_le_right _ _)).hit (exp_pos _).le hm

theorem Realizes.single (ha : R.Realizes j S b) (hm : 1 ≤ M) :
    R.RectangleBound (R.hitScore none S M) (exp (weightPrice s j * b)) := by
  cases j
  · simpa only [zero_add,tuplePrice,mul_zero,sub_zero] using
      (R.constant_realizes true).free ha hm
  simpa only [add_zero,tuplePrice,mul_zero,sub_zero] using
    ha.free (R.constant_realizes false) hm

theorem both_rectangles (R : Run P) (hm : 1 ≤ M) :
    R.RectangleBound (R.hitScore none (fun i w v =>
      R.overlapScore true i w v + R.overlapScore false i w v) M) R.jointPrice := by
  rw [← R.joint_price]
  exact (R.overlap_power (zero_le_one.trans hm)).hit (exp_pos _).le hm

end Subthree.Run
