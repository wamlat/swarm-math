import Subthree.LikelihoodPolynomialError

/-! Bound the weighted discrepancy of a polynomial whose bounded coefficients may depend on the cell and the column. -/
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
variable {d p q : ℕ}
open FactorTerm
open Regular MeasureTheory
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)
variable {A : Type} [Fintype A]

def polynomialLoss (ds : A → List ℕ) (w : H.Label → R.Row i → ℝ)
    (c : A → H.Label → R.Col i → ℝ) :=
  B.loss (R.columnWeights j i) w
    (fun a v y => ∑ s, c s a v * measurementProduct h B (ds s) a v y)
    (fun a v => ∫ u, ∑ s, c s a v * ((ds s).map (gaussianMeasurement h B a v u)).prod
      ∂Frame.stdLaw (R.quadIndex i ⊕ R.Row i))

lemma polynomialLoss_le (ds : A → List ℕ) (w : H.Label → R.Row i → ℝ)
    (c : A → H.Label → R.Col i → ℝ) (hc : ∀ s a v, |c s a v| ≤ b) :
    polynomialLoss h B ds w c ≤ ∑ s, b * measurementLoss h B (ds s) w := by
  have he := B.polynomial_bound (R.columnWeights j i) w c
    (fun s => measurementProduct h B (ds s)) (fun s => referenceMoment h B (ds s)) hc
  refine le_trans (le_of_eq ?_) he
  unfold polynomialLoss
  apply congrArg (B.loss _ _ _)
  funext a v
  rw [integral_finsetSum _ (fun s _ => (standard_integrable h B (ds s) a v).const_mul
    (c s a v))]
  simp only [integral_const_mul,referenceMoment_standard]

end Subthree.Run
