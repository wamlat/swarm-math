import Subthree.RunColumnLaws

/-! The graph vectors for the selection lemma have the required uniform bound, independent of either chosen law. -/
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

open Approximation
variable {L : Filter ℕ}

variable {i : ℕ} {F ε a : ℝ}

open Rates
variable {f g : ℕ → ℝ}

variable {Y : R.Keeps i} {σ₀ ρ₀ : Weights (R.Row i)}

variable {ξ : ℝ}

variable {Z : ∀ i, R.Keeps i} {π₀ θ μ₁ τ : ∀ i, Weights (R.Row i)}

variable {Γ : ∀ i, Bool → Weights (R.Col i)} {γ₀ : Bool → Weights (R.Col i)}


open Features

def pivotVector (R : Run P) (j : Bool) (t F : ℝ) (i : ℕ) (Y : R.Keeps i)
    (π₀ : Weights (R.Row i)) (γ₀ : Bool → Weights (R.Col i)) :=
  Features.observe π₀ γ₀ (R.maskedPivot j t F i Y) (R.columnFactor j t i)

lemma pivotVector_bound (R : Run P) (j : Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) (hf : 1 ≤ F)
    (i : ℕ) (Y : R.Keeps i) (π₀ : Weights (R.Row i)) (γ₀ : Bool → Weights (R.Col i))
    (v : R.Row i) :
    ‖R.pivotVector j t F i Y π₀ γ₀ v‖ ≤ lengthBound (1/R.c) := by
  apply Features.length π₀ γ₀ (R.maskedPivot_mem j t (zero_lt_one.trans_le hf) i Y)
  intro l w y
  have h := R.columnFactor_mem j ht i l w y
  exact (abs_of_nonneg h.1).trans_le h.2

def chosenRate (R : Run P) (ξ : ℝ) (k : ℕ) :=
  R.pivotBudget ξ k (regularCost (lengthBound (1/R.c)))

lemma chosenRate_degree (R : Run P) (ξ : ℝ) (k : ℕ) :
    Degree (R.chosenRate ξ k) (1/2) :=
  R.pivotBudget_degree ξ k (regularCost_degree _)

end Subthree.Run
