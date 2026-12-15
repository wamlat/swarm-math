import Subthree.ResponseAbsMoments

/-! The graph coefficient pair bound in terms of traces, at every natural order. -/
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
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)

lemma quadMatrix_trace (a : H.Label) (u v : R.Col i) :
    (quadMatrix h B a u * quadMatrix h B a v).trace =
      ⟪quadBlock h B a u,quadBlock h B a v⟫ := by
  rw [← quadMatrix_symm h B a u,← inner_trace,quadMatrix,quadMatrix,
    inner_neg_left,inner_neg_right,neg_neg]
  exact flat_inner (Equiv.refl _) _ _

theorem BlockPair.absolute {p : ℕ} (hp : BlockPair h B p b) (a : H.Label) :
    (R.pwr i : ℝ)^p * (R.columnWeights j i).avg (fun u v =>
      |⟪linBlock h B a u,linBlock h B a v⟫|^p +
      |(quadMatrix h B a u * quadMatrix h B a v).trace|^p) ≤ 2*(1+b) := by
  simp only [quadMatrix_trace,Weights.avg_add,mul_add ((R.pwr i : ℝ)^p),two_mul]
  exact add_le_add (abs_pair (by positivity) (hp a).1) (abs_pair (by positivity) (hp a).2)

end Subthree.Run
