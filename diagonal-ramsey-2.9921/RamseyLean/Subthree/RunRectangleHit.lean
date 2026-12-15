import Subthree.RunRectangleDiagonal

/-! Both versions of the power test yield bounds for the rectangle payoff used in the reduction. -/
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


lemma hit_open (j : Bool) (S : R.Scores) (hm : 0 ≤ M) (i : ℕ) (w v : R.Row i) (h : w ≠ v) :
    R.hitScore (some j) S M i w v = R.edgeCap j S M i w v := by
  have h' : w.val ≠ v.val := fun he => h (Subtype.ext he)
  by_cases he : (R.x i).C.edge w.val v.val = j
  · simp [hitScore,Ramsey.payoff,edgeCap,capped,Colour.Adj,h',he]
  simp [hitScore,Ramsey.payoff,edgeCap,Colour.Adj,h',he,Ne.symm he,min_eq_right hm]

theorem FreePower.hit (h : R.FreePower (R.capped S M) D) (hd : 0 ≤ D) (hm : 1 ≤ M) :
    R.RectangleBound (R.hitScore none S M) D := by
  have hu := h.rectangles hd (capped_range S (zero_le_one.trans hm)) hm
  have he : R.hitScore none S M = R.capped S M := by
    funext i w v
    simp [hitScore,Ramsey.payoff,capped]
  rw [he]
  exact hu

theorem CliquePower.hit (h : R.CliquePower j (R.edgeCap j S M) D) (hd : 0 ≤ D) (hm : 1 ≤ M) :
    R.RectangleBound (R.hitScore (some j) S M) D := by
  have h0 := zero_le_one.trans hm
  have he := edgeCap_range j S h0
  exact (h.rectangles hd he hm).diagonal h0 he (fun _ _ => min_le_left _ _) (hit_open j S h0)

end Subthree.Run
