import Subthree.RunLikelihoodMajorant

/-! Use comparisons for a test and its negative to estimate the absolute discrepancy of the original test. -/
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
variable {g g' : ScalarTest}

lemma negative_test (hφ : BoundedTest φ) : BoundedTest (fun z => -φ z) := by
  obtain ⟨hc,C,hC⟩ := hφ
  exact ⟨hc.neg,C,fun z => by rw [abs_neg]; exact hC z⟩

lemma scalarLoss_sandwich (he : 0 ≤ ε)
    (hu : R.Dominates (transform φ f) g ε)
    (hv : R.Dominates (transform (fun z => -φ z) f) g' ε)
    {w : H.Label → R.Row i → ℝ} (hw : ∀ a x, w a x ∈ Set.Icc (0:ℝ) 1) :
    scalarLoss h B (transform φ f) w ≤ scalarLoss h B g w + scalarLoss h B g' w + ε := by
  unfold scalarLoss
  apply B.loss_sandwich _ hw he (fun a v => (hu h B a v).1) (fun a v => (hv h B a v).1)
    (fun a v => (hu h B a v).2)
  intro a v
  have ht := (hv h B a v).2
  simp only [normalValue,transform,integral_neg] at ht ⊢
  exact ht

end Subthree.Run
