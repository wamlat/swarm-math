import Subthree.LikelihoodIntegral

/-! An explicit square root of the two-block reference covariance on every cell. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)
variable [DecidableEq W] [DecidableEq I] [DecidableEq J]
variable {m k l : ℕ} {D : Split μ A}
namespace Coordinates
variable (U : Coordinates D y z m δ)
variable {d p q : ℕ}
  {x : V → Vec J} {T : V → Vec (I × I)} {Y : V → Vec (Fin d → I ⊕ J)}
open FactorTerm
open MeasureTheory Regular

def referenceRoot (a : A) :=
  diagonalMap ((√(√(m:ℝ)))⁻¹ • U.p a) ((√(m:ℝ))⁻¹ • U.q a)

omit [DecidableEq I] in
lemma projection_scale (hp : IsProj P) (hn : 0 ≤ n) :
    ((√n)⁻¹ • P) * ((√n)⁻¹ • P)ᵀ = n⁻¹ • P := by
  rw [Matrix.transpose_smul,hp.symm,Matrix.smul_mul,Matrix.mul_smul,hp.square,
    smul_smul,← sq,inv_pow,Real.sq_sqrt hn]

lemma reference_covariance (a : A) :
    pairTensor (U.referenceRoot a * (U.referenceRoot a)ᵀ) = U.modelCov a := by
  simp only [referenceRoot,modelCov,diagonalMap,Matrix.fromBlocks_transpose,
    Matrix.transpose_zero,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero,projection_scale (U.p_proj a) (sqrt_nonneg _),
    projection_scale (U.q_proj a) U.size.le]

def referenceSample (a : A) (w : I ⊕ J → ℝ) :=
  U.referenceRoot a * Tensor.vec w


end Coordinates

end Subthree.Frob.Residual.Retain
