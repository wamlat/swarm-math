import Subthree.RunFreePower

/-! Both colored clique power inequalities for arbitrary bounded tests below the priced exponential. -/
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

theorem red_power (hb : B.Matches T) (hd : B.Affords c) (hr : R.InRange K M)
    (hj : R.OnEdges true K)
    (he : ∀ i w v, K i w v ≤ exp (R.overlapScore true i w v + T i w v)) :
    R.CliquePower true K (tuplePrice s (-log (R.limitingDen true)) c (P.a/s.w)) := by
  intro k σ D hs hσ
  apply covered_tuples (J := R.remaining true) (M := M^k) (R.restricted_matches true) hb
    (R.restricted_affords true) hd hs (fun i v w => survives_mem _ _ _ _)
    (.of_forall fun i => hr.test_bound i) (.of_forall fun i => hj.cover hr he i)
  filter_upwards [paid_red B k,hσ] with i hi hi' v hv
  exact hi v (hi' v hv)

theorem blue_power (ha : A.Matches S) (hc : A.Affords b) (hr : R.InRange K M)
    (hj : R.OnEdges false K)
    (he : ∀ i w v, K i w v ≤ exp (S i w v + R.overlapScore false i w v)) :
    R.CliquePower false K (tuplePrice s b (-log (R.limitingDen false)) (P.c/s.w)) := by
  intro k σ D hs hσ
  apply covered_tuples (J := R.remaining false) (M := M^k) ha (R.restricted_matches false)
    hc (R.restricted_affords false) hs (fun i v w => survives_mem _ _ _ _)
    (.of_forall fun i => hr.test_bound i) (.of_forall fun i => hj.cover hr he i)
  filter_upwards [paid_blue A k,hσ] with i hi hi' v hv
  exact hi v (hi' v hv)

end Subthree.Run
