import Subthree.LikelihoodReferenceLaw

/-! All the graph measurement monomials are integrable under the cell reference law. -/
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

lemma homogeneous_integrable (fs : List FactorTerm) (a : H.Label) (v : R.Col i) :
    Integrable (fun w => homogeneous h B fs a v (B.referenceSample a w))
      (Frame.stdLaw (R.quadIndex i ⊕ R.Row i)) := by
  have hh : ‖B.p a‖ ≤ ‖B.p a‖ / √(R.pwr i : ℝ) * √(R.pwr i : ℝ) :=
    (div_mul_cancel₀ _ (Real.sqrt_pos.mpr B.size).ne').symm.le
  exact B.observable_integrable a v (observable_product (linBlock h B a) (quadBlock h B a)
    (fun _ => rfl) (quadMatrix_support h B a) (B.p_proj a).symm B.size.le hh fs)

lemma distribution_integrable (ds : List ℕ) (fs : List FactorTerm)
    (a : H.Label) (v : R.Col i) :
    Integrable (fun w => distribution h B ds fs a v (B.referenceSample a w))
      (Frame.stdLaw (R.quadIndex i ⊕ R.Row i)) := by
  induction ds generalizing fs with
  | nil =>
    rw [distribution_nil]
    exact homogeneous_integrable h B fs a v
  | cons d ds ih =>
    cases d with
    | zero => rw [distribution_zero]; exact ih _
    | succ d =>
      rw [distribution_succ]
      exact (ih _).sub (ih _)

end Subthree.Run
