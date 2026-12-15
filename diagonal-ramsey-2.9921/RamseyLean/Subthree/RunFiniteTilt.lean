import Subthree.RunDeletions

/-! The finite requirements for the regular tilt of Section 26. The tolerance and maximum tested moment are independent. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}


structure Trial (R : Run P) (i : ℕ) where
  g : R.Row i → R.Col i → ℝ
  D : R.RowMap i

def Trial.excess (q : R.Trial i) (j : Bool) (b : ℝ) :=
  (R.rowWeights i).mean fun v => max (Pivot.rowCost (R.columnWeights j i) (q.g v) - b) 0

lemma Trial.excess_nn (q : R.Trial i) (j : Bool) (b : ℝ) :
    0 ≤ q.excess j b := (R.rowWeights i).mean_nonneg fun _ => le_max_right _ _

def Trial.error (q : R.Trial i) (j : Bool) :=
  R.code j i (fun v y => q.g v y - 1) - q.D * R.code j i (R.normalized j i)

def Trial.distance (q : R.Trial i) (j : Bool) (S : R.Scores) :=
  ‖R.squareCode i (R.overlapScore j i) * q.Dᵀ - R.squareCode i (S i)‖

structure Trial.Good (q : R.Trial i) (j : Bool) (S : R.Scores) (b : ℝ) (C : ℕ → ℝ)
    (m : ℕ) (ε : ℝ) : Prop where
  nn : ∀ v y, 0 ≤ q.g v y
  powers : ∀ p ≤ m, powerAvg (R.rowWeights i) (R.columnWeights j i) q.g p ≤ C p
  contraction : Op q.D 1
  mixed : Top (q.error j) ((R.pwr i:ℝ)^2) ε
  action : q.distance j S ≤ ε
  cost : q.excess j b ≤ ε

def Trials (R : Run P) (j : Bool) (S : R.Scores) (b : ℝ) :=
  ∃ C : ℕ → ℝ, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in U, ∃ q : R.Trial i, q.Good j S b C m ε

theorem Trials.choose (h : R.Trials j S b) :
    ∃ (C : ℕ → ℝ) (k : ℕ → ℕ) (q : ∀ i, R.Trial i), Tendsto k U atTop ∧
      ∀ᶠ i in U, (q i).Good j S b C (k i) (Ultra.allowance (k i)) := by
  obtain ⟨C,hc⟩ := h
  obtain ⟨k,hk,_,hh⟩ := Ultra.select
    (fun m i => ∃ q : R.Trial i, q.Good j S b C m (Ultra.allowance m))
    (fun m => hc m _ (Ultra.allowance_pos m))
  obtain ⟨q,hq⟩ := along_choice (X := R.Trial) (fun _ => ⟨0,0⟩)
    (H := fun i q => q.Good j S b C (k i) (Ultra.allowance (k i))) hh
  exact ⟨C,k,q,hk,hq⟩

end Subthree.Run
