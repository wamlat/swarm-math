import Subthree.MatrixFamily

/-! Recover the symmetric matrices of the selected spectrum from mixed third moments. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)

def uncut (n : ℝ) (l : I × I) := n • Quad.cov μ x (fun w => D.z w l ())

lemma uncut_symm (n : ℝ) (l : I × I) : (D.uncut n l)ᵀ = D.uncut n l := by
  rw [uncut,Matrix.transpose_smul,Quad.cov_symm]

lemma uncut_table (n : ℝ) :
    table (D.uncut n) = n • ((Quad.features μ x x)ᵀ * analysis μ D.z) := by
  ext ⟨i,j⟩ l
  simp only [table,uncut,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Quad.cov_entry,
    Weights.mean,Matrix.mul_apply,Matrix.transpose_apply,Quad.feature_entry,analysis,rows]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (μ.nonneg _),mul_comm (x w i () * x w j ())]

lemma uncut_factor (n : ℝ) :
    table (D.uncut n) = D.basis.q.Q * Matrix.diagonal (D.g n) := by
  rw [D.uncut_table,D.mixed_eq,← Matrix.mul_smul,← Matrix.diagonal_smul]
  rfl

lemma uncut_diagonal (n : ℝ) :
    (table (D.uncut n))ᵀ * table (D.uncut n) =
      Matrix.diagonal (fun j => D.g n j ^ 2) := by
  rw [D.uncut_factor,Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.mul_assoc,
    D.basis.q.ortho.cancel,Matrix.diagonal_mul_diagonal]
  simp only [sq]

lemma uncut_trace (n : ℝ) : (sumGram (D.uncut n)).trace = n^2 * D.mass := by
  rw [trace_sumGram,← gram_columns,D.uncut_diagonal,Matrix.trace_diagonal,D.g_sum]


end Band

end Residual

end Subthree.Frob
