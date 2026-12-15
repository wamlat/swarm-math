import Subthree.GramPreserves

/-! The encoded overlap is exactly the scaled Gram matrix. The
rectangular factor itself has Frobenius norm at most a constant
times the power. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}

lemma encode_gram (μ : Weights W) (ν : Weights V) (R : W → V → ℝ) (s : ℝ) :
    encode μ μ (Weighted.gram ν R s) =
      s⁻¹ • (encode μ ν R * (encode μ ν R)ᵀ) := by
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    encode,Matrix.of_apply,Weighted.gram_eq,Weights.mean,sum_div,mul_sum]
  apply sum_congr rfl
  intro y _
  have he : ν.mass y = √(ν.mass y) * √(ν.mass y) := (Real.mul_self_sqrt (ν.nonneg _)).symm
  conv_lhs => rw [he]
  ring

lemma encode_length (μ : Weights W) (ν : Weights V) (hs : 0 ≤ s)
    (h : ∀ i y, |R i y| ≤ s) : ‖encode μ ν R‖ ≤ s := by
  apply le_of_sq_le_sq _ hs
  rw [encode_norm]
  exact μ.mean_le fun i => ν.mean_le fun y =>
    by rw [← sq_abs (R i y)]; exact pow_le_pow_left₀ (abs_nonneg _) (h i y) _

lemma encode_factor {n r : ℝ} (h : Weighted.Input μ ν R n r u η c) :
    ‖n⁻¹ • encode μ ν R‖ ≤ 2/c := by
  have hc := h.tests.param
  have hn := h.power
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hn,mul_comm]
  exact encode_length μ ν (by positivity) h.size

end Subthree.Frob
