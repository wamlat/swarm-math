import Subthree.RetentionChangeGaussian

/-! Direct sums of coefficient maps act separately and retain the common operator bound. -/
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

def diagonalMap (P : Matrix I I ℝ) (Q : Matrix J J ℝ) := Matrix.fromBlocks P 0 0 Q

lemma diagonal_vec (P : Matrix I I ℝ) (Q : Matrix J J ℝ) (x : Vec I) (v : Vec J) :
    diagonalMap P Q * pairVec x v = pairVec (P*x) (Q*v) := by
  ext i j
  cases i <;> simp [diagonalMap,pairVec,Matrix.mul_apply,Fintype.sum_sum_type] <;> rfl

lemma diagonal_op (hp : Op P b) (hq : Op Q b) (hb : 0 ≤ b) : Op (diagonalMap P Q) b := by
  apply Tensor.op_of_cols hb
  intro w
  let u : Vec I := Matrix.of fun i => w (.inl i)
  let v : Vec J := Matrix.of fun j => w (.inr j)
  have he : w = pairVec u v := by ext i; cases i <;> rfl
  rw [he,diagonal_vec]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,pair_norm,pair_norm,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hp _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hq _) _)

lemma independent_transform (P : Matrix I I ℝ) (Q : Matrix J J ℝ) (x : Vec I) (v : Vec J) :
    amplify Bool (diagonalMap P Q) * independent x v = independent (P*x) (Q*v) := by
  simp only [independent,two,Matrix.mul_add,amplify_word,diagonal_vec,Matrix.mul_zero]

end Subthree.Frob.Residual.Retain
