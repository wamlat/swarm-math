import Subthree.RunPivotTest

/-! Unrestricted products satisfy the power bound. For clique histories the test vanishes on discarded rows. -/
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

theorem free_power
    (ha : A.Matches S) (hb : B.Matches T) (hc : A.Affords b) (hd : B.Affords c)
    (hr : R.InRange K M) (he : ∀ i w v, K i w v ≤ exp (S i w v + T i w v)) :
    R.FreePower K (tuplePrice s b c 0) := by
  intro k σ D hs _
  apply covered_tuples (J := fun _ _ _ => 1) (M := M^k) ha hb hc hd hs
    (fun _ _ _ => ⟨zero_le_one,le_rfl⟩) (.of_forall fun i => hr.test_bound i)
  · exact .of_forall fun i v w => by rw [one_mul]; exact hr.test_exp he i v w
  filter_upwards [paid_start A B k] with i hi v _
  exact hi v

def OnEdges (R : Run P) (j : Bool) (K : R.Scores) :=
  ∀ i (w v : R.Row i), ¬ (R.x i).C.Adj j w.val v.val → K i w v = 0

lemma OnEdges.cover (h : R.OnEdges j K) (hr : R.InRange K M)
    (he : ∀ i w v, K i w v ≤ exp (S i w v + T i w v))
    (i : ℕ) (v : R.Tuple k i) (w : R.Row i) :
    R.tests K i v w ≤ R.remaining j i v w * exp (R.totalScore S i v w + R.totalScore T i v w) := by
  unfold remaining survives
  split
  · rw [one_mul]
    exact hr.test_exp he i v w
  · next hn =>
    obtain ⟨l,hl⟩ := not_forall.mp hn
    rw [zero_mul]
    unfold tests
    exact (prod_eq_zero (f := fun l => K i w (v l)) (mem_univ l) (h i w (v l) hl)).le

end Subthree.Run
