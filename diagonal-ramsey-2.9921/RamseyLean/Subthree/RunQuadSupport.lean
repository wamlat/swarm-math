import Subthree.ResponseMatrixSymmetry

/-! The blocks obey exact support identities and dimension-independent size bounds. -/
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

lemma quadMatrix_symm (a : H.Label) (v : R.Col i) :
    (quadMatrix h B a v)ᵀ = quadMatrix h B a v := by
  rw [quadMatrix_eq,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,rawMatrix,Matrix.transpose_neg,signal_symm,Matrix.mul_assoc]

lemma quadMatrix_support (a : H.Label) (v : R.Col i) :
    B.p a * quadMatrix h B a v = quadMatrix h B a v := by
  rw [quadMatrix_eq,Coordinates.p,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    whitening_range]

lemma linBlock_support (a : H.Label) (v : R.Col i) :
    B.q a * linBlock h B a v = linBlock h B a v := by
  rw [linBlock,Coordinates.linCoeff_eq,Coordinates.q,Matrix.mul_smul,← Matrix.mul_assoc,
    whitening_range]

lemma block_sizes (a : H.Label) (v : R.Col i) :
    ‖linBlock h B a v‖ ≤ 2/R.c ∧ ‖quadMatrix h B a v‖ ≤ 2*(2/R.c) := by
  have he := coeffColumn_bound h B a v
  rw [coeff_blocks] at he
  exact Residual.Retain.packed_bound _ _ he

end Subthree.Run
