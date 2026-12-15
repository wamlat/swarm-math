import Subthree.ResponseConeMap

/-! Recover the matrix of the quadratic block, with the negative sign in the likelihood polynomial convention. -/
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

open Localize (whitening whitening_op)

def quadMatrix (a : H.Label) (v : R.Col i) :=
  -Quad.flatten (quadBlock h B a v)

lemma quadMatrix_eq (a : H.Label) (v : R.Col i) :
    quadMatrix h B a v = coeffWeight h B a v •
      (whitening (B.quad a) δ * rawMatrix j y (D.event (parent h a)) i v *
        (whitening (B.quad a) δ)ᵀ) := by
  rw [quadMatrix,quadBlock,Coordinates.quadCoeff_eq]
  have hf (r : ℝ) (x : Vec (R.quadIndex i × R.quadIndex i)) :
      Quad.flatten (r • x) = r • Quad.flatten x := rfl
  rw [hf,Quad.kron_action,rawMatrix,Matrix.mul_neg,Matrix.neg_mul,smul_neg,Matrix.mul_assoc]
  rfl

lemma quadMatrix_off (a : H.Label) (hp : ¬0 < prob R.rowWeights (D.event (parent h a))) :
    quadMatrix h B a = fun _ => 0 := by
  funext v
  rw [quadMatrix_eq,coeffWeight,ite_eq_right hp,zero_smul]

end Subthree.Run
