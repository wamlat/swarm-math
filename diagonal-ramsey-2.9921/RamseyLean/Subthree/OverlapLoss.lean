import Subthree.ProductTrace

/-! The overlap removed by compression is a Gram kernel with small Frobenius norm. -/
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

variable [DecidableEq I] {F : Matrix I I ℝ}

omit [Fintype W] in
lemma lost_kernel (hf : IsProj F) (x : W → Vec I) (w j : W) :
    kernel x w j - Band.projected x F w j = Band.projected x (1-F) w j := by
  rw [Band.projected,Band.projected,Band.projected_kernel x hf,
    Band.projected_kernel x hf.compl,Matrix.sub_mul,Matrix.one_mul,inner_sub_right,
    kernel,real_inner_comm (x j) (x w)]

omit [DecidableEq I] in
lemma projected_encode (hf : IsProj F) (μ : Weights W) (x : W → Vec I) :
    encode μ μ (Band.projected x F) = analysis μ x * F * (analysis μ x)ᵀ := by
  rw [Band.projected,← analysis_left,analysis_map,Matrix.transpose_mul,Matrix.transpose_transpose,
    hf.symm,← Matrix.mul_assoc _ F,Matrix.mul_assoc (analysis μ x) F F,hf.square]

lemma lost_norm (hf : IsProj F) (h : Variance μ x b) (hb : 0 ≤ b) :
    ‖encode μ μ (kernel x) - encode μ μ (Band.projected x F)‖ ≤ b*‖1-F‖ := by
  rw [← encode_sub]
  simp only [lost_kernel hf,projected_encode hf.compl]
  have ho : Op (analysis μ x) (√b) := h.analysis_op hb
  apply (Op.right (ho.transpose (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) _).trans
  apply (mul_le_mul_of_nonneg_left (ho _) (Real.sqrt_nonneg _)).trans_eq
  rw [← mul_assoc,Real.mul_self_sqrt hb]

end Residual

end Subthree.Frob
