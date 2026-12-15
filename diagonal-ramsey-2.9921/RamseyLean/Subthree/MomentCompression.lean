import Subthree.QuadraticPrior

/-! Gram moments under a Euclidean contraction, including higher tensor features. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

lemma gram_order {A : Matrix I W ℝ} {B : Matrix J I ℝ} (h : Op B 1) :
    (Aᵀ*A - (B*A)ᵀ*(B*A)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · simp only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose]
  intro v
  let Z := Tensor.vec v
  have he := pow_le_pow_left₀ (norm_nonneg _) (h (A*Z)) 2
  rw [one_mul,← Matrix.mul_assoc,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    move_left,move_left,← Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ] at he
  have hh := sub_nonneg.mpr he
  rw [← inner_sub_right,← Matrix.sub_mul,entries] at hh
  simpa only [Z,Tensor.vec,Matrix.mul_apply,Matrix.of_apply,star_trivial,
    Matrix.mulVec,dotProduct] using hh

lemma kernel_order {B : Matrix J I ℝ} (h : Op B 1) (x : W → Vec I) :
    (Matrix.of (kernel x) - Matrix.of (kernel fun i => B*x i)).PosSemidef := by
  rw [← columns_gram,← columns_gram]
  exact gram_order (A := columns x) h

lemma compressed_moments {B : Matrix J I ℝ} (h : Op B 1) (μ : Weights W)
    (x : W → Vec I) (p : ℕ) :
    μ.avg (fun i j => kernel (fun w => B*x w) i j ^ p) ≤
      μ.avg (fun i j => kernel x i j ^ p) :=
  moment_compare μ (kernel_positive _) (kernel_positive _) (kernel_order h x) _


end Residual

end Subthree.Frob
