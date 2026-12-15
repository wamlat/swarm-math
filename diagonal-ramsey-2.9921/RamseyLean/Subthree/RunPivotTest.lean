import Subthree.RunBluePayment

/-! The fixed-length power test and elementary bounds for products of nonnegative pair functions. -/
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

def tests (R : Run P) (K : R.Scores) (i : ℕ) (v : R.Tuple k i) (w : R.Row i) :=
  ∏ l, K i w (v l)

def Power (R : Run P) (H : ∀ k i, R.Tuple k i → Prop) (K : R.Scores) (d : ℝ) :=
  ∀ (k : ℕ) (σ : ∀ i, Weights (R.Tuple k i)) (D : ℝ),
    (∀ᶠ i in U, Ent.Density (σ i) (R.sample k i) D) →
    (∀ᶠ i in U, ∀ v, 0 < (σ i).mass v → H k i v) →
    AtMost (fun i => (σ i).mean fun v => (R.rowWeights i).mean (R.tests K i v)) (d^k)

def FreePower (R : Run P) (K : R.Scores) (d : ℝ) := R.Power (fun _ _ _ => True) K d
def CliquePower (R : Run P) (j : Bool) (K : R.Scores) (d : ℝ) :=
  R.Power (fun _ => R.clique j) K d

def InRange (R : Run P) (K : R.Scores) (M : ℝ) := ∀ i w v, 0 ≤ K i w v ∧ K i w v ≤ M

lemma InRange.test_bound (h : R.InRange K M) (i : ℕ) (v : R.Tuple k i) (w : R.Row i) :
    R.tests K i v w ≤ M^k := by
  unfold tests
  apply (prod_le_prod₀ (s := univ) (fun l _ => (h i w (v l)).1) (fun l _ => (h i w (v l)).2)).trans
  simp

lemma InRange.test_exp (h : R.InRange K M) (he : ∀ i w v, K i w v ≤ exp (S i w v + T i w v))
    (i : ℕ) (v : R.Tuple k i) (w : R.Row i) :
    R.tests K i v w ≤ exp (R.totalScore S i v w + R.totalScore T i v w) := by
  rw [totalScore,totalScore,← sum_add_distrib,Real.exp_sum]
  exact prod_le_prod₀ (s := univ) (fun l _ => (h i w (v l)).1) (fun l _ => he i w (v l))

end Subthree.Run
