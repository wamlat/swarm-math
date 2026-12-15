import Subthree.SmallProjection

/-! Compression of an entire matrix family with one projection. -/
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

variable {A : J → Matrix I I ℝ} {F : Matrix I I ℝ}

def compress (F : Matrix I I ℝ) (A : J → Matrix I I ℝ) (j : J) := F*A j*F

lemma sumGram_pos (A : J → Matrix I K ℝ) : (sumGram A).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (A i)

lemma gram_right (hf : Op F 1) (M : Matrix K I ℝ) :
    (M*Mᵀ - M*F*(M*F)ᵀ).PosSemidef := by
  have hh := gram_order (A := Mᵀ) (Op.transpose hf zero_le_one)
  rwa [← Matrix.transpose_mul M F,Matrix.transpose_transpose,Matrix.transpose_transpose] at hh

lemma compression_order (hf : IsProj F) (A : J → Matrix I I ℝ) :
    (F*sumGram A*F - sumGram (compress F A)).PosSemidef := by
  rw [sumGram,Matrix.mul_sum,Matrix.sum_mul,sumGram,← sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro i _
  have he := gram_right hf.bound (F*A i)
  rw [Matrix.transpose_mul F (A i),hf.symm,← Matrix.mul_assoc (F*A i),
    Matrix.mul_assoc F (A i)] at he
  exact he

omit [Fintype J] in
lemma compress_symm (hf : IsProj F) (hs : ∀ j, (A j)ᵀ = A j) (j : J) :
    (compress F A j)ᵀ = compress F A j := by
  rw [compress,Matrix.transpose_mul,Matrix.transpose_mul,hf.symm,hs,Matrix.mul_assoc]


end Residual

end Subthree.Frob
