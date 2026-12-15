import Subthree.RunRectangleFree

/-! The mixed price uses the opposite color's factor and the full overlap of the tested color. -/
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


theorem Realizes.mixed (j : Bool) (ha : R.Realizes (!j) S b) (hm : 1 ≤ M) :
    R.RectangleBound (R.hitScore (some j)
      (fun i w v => R.overlapScore j i w v + S i w v) M)
      (R.edgePrice j * exp (weightPrice s (!j) * b)) := by
  have h0 := zero_le_one.trans hm
  have hr := edgeCap_range j (fun i w v => R.overlapScore j i w v + S i w v) h0
  obtain ⟨A,hA,hb⟩ := ha
  cases j
  · change R.RectangleBound _ (R.edgePrice false * exp (weightPrice s true*b))
    rw [← R.blue_price]
    apply CliquePower.hit _ (exp_pos _).le hm
    apply blue_power hA hb hr (edgeCap_support _ _ _)
    intro i w v
    rw [add_comm]
    exact edgeCap_le _ _ _ i w v
  change R.RectangleBound _ (R.edgePrice true * exp (weightPrice s false*b))
  rw [← R.red_price]
  exact (red_power hA hb hr (edgeCap_support _ _ _)
    (edgeCap_le _ _ _)).hit (exp_pos _).le hm

theorem overlap_rectangles (R : Run P) (j : Bool) (hm : 1 ≤ M) :
    R.RectangleBound (R.hitScore (some j) (R.overlapScore j) M) (R.edgePrice j) := by
  simpa only [mul_zero,exp_zero,mul_one,add_zero] using
    Realizes.mixed j (R.constant_realizes (!j)) hm

end Subthree.Run
