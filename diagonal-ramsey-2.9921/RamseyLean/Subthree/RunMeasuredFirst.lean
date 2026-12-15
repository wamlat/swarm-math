import Subthree.LikelihoodTraceCenter

/-! The first-order polynomial is the linear measurement minus half the first centered quadratic measurement. -/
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

lemma measured_linear (a : H.Label) (v : R.Col i) (w : R.Row i) :
    measured h B a v (B.normalized a w) 0 =
      √(R.pwr i : ℝ) * ⟪B.v a w,linBlock h B a v⟫ := by
  simp only [measured,FactorTerm.measure,FactorTerm.value,Coordinates.normalized,Localize.stacked,
    read_right]

lemma measured_quadratic (a : H.Label) (v : R.Col i) (w : R.Row i) (d : ℕ) :
    measured h B a v (B.normalized a w) (d+1) =
      √(R.pwr i : ℝ) * ⟪B.u a w,(quadMatrix h B a v)^(d+1)*B.u a w⟫ -
        ((quadMatrix h B a v)^(d+1)).trace := by
  simp only [measured,FactorTerm.measure,FactorTerm.value,Coordinates.normalized,Localize.stacked,
    read_left]

lemma measured_first (a : H.Label) (v : R.Col i) (w : R.Row i) :
    ⟪B.input a w,coeffColumn h B a v⟫ =
      measured h B a v (B.normalized a w) 0 - measured h B a v (B.normalized a w) 1 / 2 := by
  rw [measured_linear,measured_quadratic h B a v w 0,Nat.zero_add,pow_one,
    coeff_blocks,Coordinates.input]
  exact first_identity rfl (B.p_proj a) (quadMatrix_support h B a v) _ _ _ _

end Subthree.Run
