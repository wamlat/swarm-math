import Subthree.LikelihoodBoundedTests

/-! Express the three clipping tests by one weighted average and a separate fourth moment. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)
variable {A : Type} [Fintype A] {p q : ℕ}
open Retain.Chaos
variable {v : R.Row i → R.Col i → ℝ} {N L : ℝ} {φ : ℝ → ℝ}

def trialAverage (j : Bool) (w : R.Row i → ℝ) (v : R.Row i → R.Col i → ℝ) (φ : ℝ → ℝ) :=
  (R.rowWeights i).mean fun x => w x * (R.columnWeights j i).mean (fun y => φ (v x y))

lemma powerAverage (v : R.Row i → R.Col i → ℝ) (N : ℝ) (p : ℕ) :
    powerAvg (R.rowWeights i) (R.columnWeights j i) (clipTrial N v) p =
      trialAverage j (fun _ => 1) v (fun z => (clipped N z)^(2*p)) := by
  simp only [trialAverage,one_mul]
  rfl

lemma priceAverage (v : R.Row i → R.Col i → ℝ) (N : ℝ) (w : R.Row i → ℝ) (Q : R.RowMap i) :
    (projectedTrial Q t (clipTrial N v)).priceTest j b w =
      trialAverage j w v (fun z => Ent.xlog (clipped N z)) - (R.rowWeights i).mean w * b := by
  simp only [Trial.priceTest,mul_sub,Weights.mean_sub,Weights.mean_right]
  rfl

lemma errorAverage (v : R.Row i → R.Col i → ℝ) (hN : 0 ≤ N) (hL : 0 < L) :
    Mixed.err (R.rowWeights i) (R.columnWeights j i) (fun x y => clipTrial N v x y - v x y) ≤
      trialAverage j (fun _ => 1) v (cappedError N L) +
      L⁻¹ * powerAvg (R.rowWeights i) (R.columnWeights j i) v 2 := by
  simp only [trialAverage,one_mul,powerAvg,Mixed.err,← Weights.mean_scale,← Weights.mean_add]
  apply Weights.mean_mono
  intro x
  apply Weights.mean_mono
  intro y
  exact clipping_tail hN hL _

end Subthree.Run
