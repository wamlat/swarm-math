import Subthree.RunReferenceExcess

/-! The signed graph discrepancy is bounded by the averaged absolute discrepancy used in the moment transfer. -/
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

lemma reference_difference (t : ℝ) (n : ℕ) (φ : ℝ → ℝ) (w : R.Row i → ℝ) :
    trialAverage j w (likelihoodTrial h B t n) φ - referenceAverage h B t n φ w ≤
      scalarLoss h B (fun s τ u => φ (truncation s τ u t n)) (fun _ => w) := by
  let D := finiteSplit R.rowWeights H i
  have he : trialAverage j w (likelihoodTrial h B t n) φ =
      D.law.mean (fun a => (R.columnWeights j i).mean fun v =>
        (D.part a).mean (fun z => w z * φ (likelihoodRow h B t n a z v))) := by
    simp only [trialAverage,← Weights.mean_scale]
    refine (D.total (fun a z => (R.columnWeights j i).mean
      (fun v => w z * φ (likelihoodRow h B t n a z v)))).trans ?_
    exact congrArg D.law.mean (funext fun a =>
      (D.part a).mean_comm _ (fun z v => w z * φ (likelihoodRow h B t n a z v)))
  rw [he,referenceAverage,scalarLoss,Coordinates.loss,← Weights.mean_sub]
  apply D.law.mean_mono
  intro a
  rw [← Weights.mean_sub]
  apply Weights.mean_mono
  intro v
  exact le_abs_self _

end Subthree.Run
