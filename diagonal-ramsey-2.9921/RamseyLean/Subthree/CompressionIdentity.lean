import Subthree.BandProduct

/-! The sum of the squared uncompressed matrices equals a sandwich by the graph analysis operator. -/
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

lemma compression_identity (n : ℝ) :
    sumGram (D.uncut n) = n^2 • ((analysis μ x)ᵀ * encode μ μ D.N * analysis μ x) := by
  rw [← table_partial,D.uncut_table,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Matrix.transpose_mul,Matrix.transpose_transpose,
    ← Matrix.mul_assoc _ (analysis μ D.z)ᵀ,Matrix.mul_assoc _ (analysis μ D.z),
    analysis_left,partial_scale,partial_contraction,sq]
  rfl

lemma compression_bound {d : ℝ} (h : Prior μ x n d b a C) :
    ‖sumGram (D.uncut n)‖ ≤ b*n * ‖encode μ μ D.N‖ := by
  have hc := div_pos h.cost h.power
  have ho : Op (analysis μ x) (√(b/n)) := h.variance.analysis_op hc.le
  rw [D.compression_identity,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (ho.right (Real.sqrt_nonneg _) _) (sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (ho.transpose (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _))
    (sq_nonneg _)).trans_eq
  rw [← mul_assoc (√(b/n)),Real.mul_self_sqrt hc.le]
  have hn := h.power
  field_simp


end Band

end Residual

end Subthree.Frob
