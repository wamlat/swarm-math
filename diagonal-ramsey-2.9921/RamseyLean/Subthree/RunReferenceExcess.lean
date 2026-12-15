import Subthree.RunReferenceAverages

/-! Any row weight in the unit interval costs at most the mean of the positive cell-column excesses. -/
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

lemma reference_excess_le (t : ℝ) (n : ℕ) (φ : ℝ → ℝ) (b : ℝ)
    (w : R.Row i → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) :
    referenceAverage h B t n φ w - (R.rowWeights i).mean w * b ≤
      referenceExcess h B t n φ b := by
  let D := finiteSplit R.rowWeights H i
  have he : (R.rowWeights i).mean w = D.law.mean (fun a => (D.part a).mean w) :=
    D.total (fun _ => w)
  rw [referenceAverage,referenceExcess,he,← Weights.mean_right,← Weights.mean_sub]
  apply D.law.mean_mono
  intro a
  rw [← (R.columnWeights j i).mean_const ((D.part a).mean w * b),← Weights.mean_sub]
  apply Weights.mean_mono
  intro v
  exact weight_excess ⟨(D.part a).mean_nonneg (fun x => (hw x).1),
    (D.part a).mean_le (fun x => (hw x).2)⟩

end Subthree.Run
