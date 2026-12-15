import Subthree.RunCliqueWalk

/-! Every active restricted product vanishes off the common neighborhood. -/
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
  {v : ∀ i, R.Tuple k i} {G J : ∀ i, R.Row i → ℝ}

lemma block_active {i : ℕ} (h : 0 < R.exponentR j i)
    (v : R.Row i) (y : R.Col i) (hy : ¬ (R.x i).C.Adj j y v.val) :
    R.block j i v y = 0 := by
  let x := R.x i
  have hn := mt (x.C.comm j v.val y).mp hy
  cases j
  · change (if x.K.b = 0 then (1:ℝ) else if x.C.Adj false v.val y then 1 else 0) = 0
    change 0 < x.K.b at h
    simp [h.ne',hn]
  · change (if x.K.r = 0 then (1:ℝ) else if x.C.Adj true v.val y then 1 else 0) = 0
    simp [x.K.rp.ne',hn]

lemma product_miss (i : ℕ) (v : R.Tuple k i) (h : 0 < R.exponentR j i)
    (y : R.Col i) (l : Fin k) (hy : ¬ (R.x i).C.Adj j y (R.vertices i v l)) :
    (R.restrictedFactor j).together i v y = 0 := by
  unfold Factor.together Pivot.product
  apply prod_eq_zero (mem_univ l)
  change R.block j i (v l) y / R.blockMass j i (v l) = 0
  rw [block_active h _ _ hy,zero_div]

end Subthree.Run
