import Subthree.BandScale

/-! A finite family of matrices stored by columns. Its Gram and partial trace identities. -/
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

def table (A : J → Matrix I K ℝ) : Matrix (I × K) J ℝ :=
  Matrix.of fun p j => A j p.1 p.2

def sumGram (A : J → Matrix I K ℝ) : Matrix I I ℝ :=
  ∑ j, A j * (A j)ᵀ

def partialTrace (D : Matrix (I × K) (I × K) ℝ) : Matrix I I ℝ :=
  Matrix.of fun i l => ∑ k, D (i,k) (l,k)

omit [Fintype J] [Fintype L] in
lemma table_gram (A : J → Matrix I K ℝ) (B : L → Matrix I K ℝ) (j : J) (l : L) :
    ((table A)ᵀ*table B) j l = ⟪A j,B l⟫ := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,inner_entries]
  rfl

lemma table_norm (A : J → Matrix I K ℝ) : ‖table A‖^2 = ∑ j, ‖A j‖^2 := by
  rw [← gram_columns,Matrix.trace]
  simp only [Matrix.diag_apply,table_gram,real_inner_self_eq_norm_sq]

lemma trace_sumGram (A : J → Matrix I K ℝ) : (sumGram A).trace = ‖table A‖^2 := by
  rw [table_norm,sumGram,Matrix.trace_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.trace_mul_comm,gram_columns]

omit [Fintype I] in
lemma table_partial (A : J → Matrix I K ℝ) :
    partialTrace (table A * (table A)ᵀ) = sumGram A := by
  ext i l
  simp only [partialTrace,table,sumGram,Matrix.sum_apply,Matrix.of_apply,
    Matrix.mul_apply,Matrix.transpose_apply]
  rw [sum_comm]


end Residual

end Subthree.Frob
