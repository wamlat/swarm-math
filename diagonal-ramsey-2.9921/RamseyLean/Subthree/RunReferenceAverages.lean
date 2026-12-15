import Subthree.RunBoundedTilts

/-! Form the weighted reference average with the same cell masses as the graph, and the positive excess over a candidate bound. -/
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
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)
open MeasureTheory Regular
variable {f : ScalarTest}
variable {v : R.Row i → R.Col i → ℝ} {N D' : ℝ} {φ : ℝ → ℝ}
open Regular.Frame

def normalAverage (t : ℝ) (n : ℕ) (φ : ℝ → ℝ) (a : H.Label) (v : R.Col i) :=
  ∫ w, normalValue h B (fun s τ u => φ (truncation s τ u t n)) a v w
    ∂stdLaw (R.quadIndex i ⊕ R.Row i)

def referenceAverage (t : ℝ) (n : ℕ) (φ : ℝ → ℝ) (w : R.Row i → ℝ) :=
  (finiteSplit R.rowWeights H i).law.mean fun a =>
    (R.columnWeights j i).mean fun v =>
      ((finiteSplit R.rowWeights H i).part a).mean w * normalAverage h B t n φ a v

def referenceExcess (t : ℝ) (n : ℕ) (φ : ℝ → ℝ) (b : ℝ) :=
  (finiteSplit R.rowWeights H i).law.mean fun a =>
    (R.columnWeights j i).mean fun v => max (normalAverage h B t n φ a v - b) 0

lemma weight_excess {r x : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    r*x - r*b ≤ max (x-b) 0 := by
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hr.1).trans
    (mul_le_of_le_one_left (le_max_right _ _) hr.2)

end Subthree.Run
