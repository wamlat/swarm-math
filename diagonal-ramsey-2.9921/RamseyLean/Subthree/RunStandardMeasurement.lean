import Subthree.LikelihoodReferenceCoordinates

/-! Express the reference moments directly using independent standard normals with no retained projections. -/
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

def gaussianMeasurement (a : H.Label) (v : R.Col i)
    (w : R.quadIndex i ⊕ R.Row i → ℝ) : ℕ → ℝ
  | 0 => ⟪Tensor.vec (fun j => w (.inr j)),linBlock h B a v⟫
  | d+1 =>
    let x := Tensor.vec (fun j => w (.inl j))
    ⟪x,(quadMatrix h B a v)^(d+1) * x⟫ - ((quadMatrix h B a v)^(d+1)).trace

lemma measured_normal (a : H.Label) (v : R.Col i) (w : R.quadIndex i ⊕ R.Row i → ℝ) :
    measured h B a v (B.referenceSample a w) = gaussianMeasurement h B a v w := by
  funext d
  cases d with
  | zero =>
    exact B.reference_linear a v (linBlock_support h B a v) (quadMatrix h B a) w
  | succ d =>
    exact B.reference_quadratic a v (quadMatrix h B a) (quadMatrix_symm h B a v)
      (quadMatrix_support h B a v) (linBlock h B a) w d

theorem referenceMoment_standard (ds : List ℕ) (a : H.Label) (v : R.Col i) :
    referenceMoment h B ds a v =
      ∫ w, (ds.map (gaussianMeasurement h B a v w)).prod
        ∂Frame.stdLaw (R.quadIndex i ⊕ R.Row i) := by
  simp only [referenceMoment,measurementProduct,measured_normal]

lemma standard_integrable (ds : List ℕ) (a : H.Label) (v : R.Col i) :
    Integrable (fun w => (ds.map (gaussianMeasurement h B a v w)).prod)
      (Frame.stdLaw (R.quadIndex i ⊕ R.Row i)) := by
  have hx := distribution_integrable h B ds [] a v
  rw [← measurementProduct_eq] at hx
  simpa only [measurementProduct,measured_normal] using hx

end Subthree.Run
