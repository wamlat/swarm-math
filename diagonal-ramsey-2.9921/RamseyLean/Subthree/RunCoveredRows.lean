import Subthree.PivotCovered

/-! Pass from the weighted finite graph multipliers to any bounded product dominated by the exponential on surviving rows. -/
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

def Factor.multiplier (a : R.Factor j) (i : ℕ) (v : R.Tuple k i) (w : R.Row i) :=
  bump (R.pwr i) (a.effect i v w / a.mass i v)

lemma Factor.multiplier_nn (a : R.Factor j) (i : ℕ) (v : R.Tuple k i) (w : R.Row i) :
    0 ≤ a.multiplier i v w := bump_nn _ _

def payment (A : R.Factor true) (B : R.Factor false) (i : ℕ) (v : R.Tuple k i)
    (J : R.Row i → ℝ) (w : R.Row i) :=
  J w * (A.multiplier i v w * B.multiplier i v w)

theorem covered_rows (ha : A.Success S b v) (hb : B.Success T c v)
    (hx : Bounded fun i => R.scoreEnergy S i (v i))
    (hy : Bounded fun i => R.scoreEnergy T i (v i))
    (hj : ∀ i w, 0 ≤ J i w ∧ J i w ≤ 1)
    (hg : ∀ᶠ i in U, ∀ w, G i w ≤ M)
    (hk : ∀ᶠ i in U, ∀ w, G i w ≤ J i w *
      exp (R.totalScore S i (v i) w + R.totalScore T i (v i) w))
    (hp : AtMost (fun i => (R.rowWeights i).mean (payment A B i (v i) (J i))) d) :
    AtMost (fun i => (R.rowWeights i).mean (G i)) d := by
  have hh := (Typical.of_energy ha.action).and (Typical.of_energy hb.action)
  apply hh.tight_pair (x := fun i => R.totalScore S i (v i))
    (y := fun i => R.totalScore T i (v i)) hx hy hg _ _ hp
  swap
  · intro w hw ht hz
    have hd : Bounded (fun i => J i (w i)) := by
      exact ⟨1,.of_forall fun i => (abs_of_nonneg (hj i _).1).le.trans (hj i _).2⟩
    exact covered (n := R.pwr) (κ := fun i => G i (w i)) (fun i => (R.x i).npos) R.pwr_limit
      ht hz hw.1 hw.2 ha.mass hb.mass hd (hk.mono fun _ hi => hi _)
  exact .of_forall fun i w => mul_nonneg (hj i w).1
    (mul_nonneg (A.multiplier_nn _ _ _) (B.multiplier_nn _ _ _))

end Subthree.Run
