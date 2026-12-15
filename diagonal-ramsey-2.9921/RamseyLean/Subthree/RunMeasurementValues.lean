import Subthree.RunMeasurementIntegral

/-! Weighted and Gaussian measurements in the same coordinates for each cell and column. -/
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

def measured (a : H.Label) (v : R.Col i) (u : R.TrialSpace i) :=
  FactorTerm.measure (R.pwr i) (linBlock h B a) (quadMatrix h B a) v u

def measurementProduct (ds : List ℕ) (a : H.Label) (v : R.Col i) (u : R.TrialSpace i) :=
  (ds.map (measured h B a v u)).prod

lemma measurementProduct_eq (ds : List ℕ) :
    measurementProduct h B ds = distribution h B ds [] := by
  funext a v w
  simp only [measurementProduct,measured,distribution,combined,FactorTerm.product,
    List.map_nil,List.prod_nil,mul_one]

def referenceMoment (ds : List ℕ) (a : H.Label) (v : R.Col i) :=
  ∫ w, measurementProduct h B ds a v (B.referenceSample a w)
    ∂Frame.stdLaw (R.quadIndex i ⊕ R.Row i)

def measurementLoss (ds : List ℕ) (w : H.Label → R.Row i → ℝ) :=
  B.loss (R.columnWeights j i) w (measurementProduct h B ds) (referenceMoment h B ds)

theorem measurementLoss_eq (ds : List ℕ) (w : H.Label → R.Row i → ℝ)
    (A : H.Label → (R.TrialSpace i → ℝ) →ₗ[ℝ] ℝ)
    (ha : ∀ a, Integrates (Frame.stdLaw (R.quadIndex i ⊕ R.Row i)) (B.referenceSample a) (A a)) :
    measurementLoss h B ds w =
      B.weightedError (R.columnWeights j i) w A (distribution h B ds []) := by
  have he (a : H.Label) (v : R.Col i) :
      referenceMoment h B ds a v = A a (distribution h B ds [] a v) := by
    rw [referenceMoment,measurementProduct_eq]
    exact (ha a _ (distribution_integrable h B ds [] a v)).symm
  rw [measurementLoss,measurementProduct_eq,Coordinates.weightedError]
  exact congrArg (B.loss _ _ _) (funext fun a => funext (he a))

end Subthree.Run
