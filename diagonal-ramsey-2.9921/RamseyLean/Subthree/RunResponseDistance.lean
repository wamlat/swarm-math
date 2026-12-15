import Subthree.RunReferenceSample

/-! The first moment of the coefficient error is controlled by the response loss. -/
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
open Regular.Frame
open Ent.Normal (pair_inner pair_norm)
variable {g : ScalarTest} {r c : ℝ} {x z : ℝ → (ℕ → ℝ) → ℝ}
variable {K D₀ : ℝ} {F₁ F₂ : Sample → ℝ}

def responseDistance (a : H.Label) (v : R.Col i) :=
  ‖coeffColumn h B a v - Residual.response ((finiteSplit R.rowWeights H i).part a)
    (B.input a) (R.normalized j i) v‖

lemma mean_responseDistance (he : 0 ≤ ε) (ht : responseLoss h B ≤ ε^2) :
    ((finiteSplit R.rowWeights H i).law.mean fun a =>
      (R.columnWeights j i).mean (responseDistance h B a)) ≤ ε := by
  apply le_of_sq_le_sq _ he
  apply (Mixed.sq_mean _ _).trans
  exact (Weights.mean_mono _ fun a => Mixed.sq_mean _ (responseDistance h B a)).trans ht

def sampleError (f : ScalarTest) (a : H.Label) (v : R.Col i) :=
  |((finiteSplit R.rowWeights H i).part a).mean
    (fun w => scalarValue h B f a v (B.normalized a w)) -
    (∫ w, normalValue h B f a v w ∂stdLaw (R.quadIndex i ⊕ R.Row i))|

lemma sampleError_eq (f : ScalarTest) :
    ((finiteSplit R.rowWeights H i).law.mean fun a =>
      (R.columnWeights j i).mean (sampleError h B f a)) =
      scalarLoss h B f (fun _ _ => 1) := by
  simp only [scalarLoss,Coordinates.loss,Coordinates.contrast,one_mul,Weights.mean_const]
  rfl

end Subthree.Run
