import Subthree.DirectionalBounds

/-! The weighted analysis matrix. Its two Gram matrices are the covariance and the encoded kernel. -/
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

def analysis (μ : Weights W) (x : W → Vec I) : Matrix W I ℝ :=
  rows μ fun i l => x i l ()

lemma analysis_left (μ : Weights W) (x : W → Vec I) :
    analysis μ x * (analysis μ x)ᵀ = encode μ μ (kernel x) := by
  ext i j
  rw [Matrix.mul_apply,encode,Matrix.of_apply,kernel,entries,mul_sum]
  refine sum_congr rfl fun l _ => mul_mul_mul_comm _ _ _ _

omit [Fintype I] in
lemma analysis_right (μ : Weights W) (x : W → Vec I) :
    (analysis μ x)ᵀ * analysis μ x = Quad.cov μ x (fun _ => 1) := by
  ext i j
  rw [Matrix.mul_apply,Quad.cov_entry,Weights.mean]
  apply sum_congr rfl
  intro w _
  simp only [analysis,rows,Matrix.of_apply,Matrix.transpose_apply,one_mul]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (μ.nonneg _)]

lemma analysis_norm (μ : Weights W) (x : W → Vec I) :
    ‖analysis μ x‖^2 = μ.mean fun i => ‖x i‖^2 := by
  rw [analysis,row_length]
  simp only [squares]
  rfl

lemma Variance.analysis_op (h : Variance μ x b) (hb : 0 ≤ b) : Op (analysis μ x) (√b) := by
  apply Op.of_action (Real.sqrt_nonneg _)
  intro v
  simp only [analysis,rows,Matrix.of_apply,mul_assoc,← mul_sum,mul_pow,
    Real.sq_sqrt (μ.nonneg _),Real.sq_sqrt hb]
  simpa only [Weights.mean,entries,Tensor.vec,Matrix.of_apply,squares] using h (Tensor.vec v)

lemma Variance.covariance (h : Variance μ x b) (hb : 0 ≤ b) :
    Op (Quad.cov μ x (fun _ => 1)) b := by
  rw [← analysis_right]
  have ho : Op (analysis μ x) (√b) := h.analysis_op hb
  intro L _ M
  have ht := Op.trans (ho.transpose (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) ho M
  rwa [Real.mul_self_sqrt hb] at ht


end Residual

end Subthree.Frob
