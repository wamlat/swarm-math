import Subthree.LinearKernel

/-! Matrix realization of weighted composition and positive kernels on zero mass spaces. -/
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

lemma encode_comp (μ : Weights W) (ν : Weights V) (ρ : Weights I)
    (L : W → V → ℝ) (M : V → I → ℝ) :
    encode μ ρ (Weighted.comp ν L M) = encode μ ν L * encode ν ρ M := by
  ext i j
  simp only [encode,Matrix.of_apply,Weighted.comp,Matrix.mul_apply,Weights.mean,mul_sum]
  apply sum_congr rfl
  intro y _
  conv_lhs => rw [← Real.mul_self_sqrt (ν.nonneg y)]
  ring

lemma encode_smul (μ : Weights W) (ν : Weights V) (T : W → V → ℝ) (n : ℝ) :
    encode μ ν (fun i y => n*T i y) = n • encode μ ν T := by
  ext i y
  simp only [encode,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_left_comm n]

lemma encode_positive (μ : Weights W) (h : (Matrix.of R).PosSemidef) :
    (encode μ μ R).PosSemidef := by
  obtain ⟨z,rfl⟩ := realize h
  rw [← analysis_left]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (analysis μ z)

lemma encode_kernel_trace (μ : Weights W) (x : W → Vec I) :
    (encode μ μ (kernel x)).trace = μ.mean fun w => ‖x w‖^2 := by
  rw [← analysis_left,Matrix.trace_mul_comm,gram_columns,analysis_norm]


end Residual

end Subthree.Frob
