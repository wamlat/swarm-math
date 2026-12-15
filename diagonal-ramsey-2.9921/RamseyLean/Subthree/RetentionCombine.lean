import Subthree.RetentionTransfer

/-! Summing higher-order tests with their actual coefficients. The estimate is uniform over the common matrix test. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

variable {D : Type} {s : Finset D} {M : D → Matrix I J ℝ} {e : D → ℝ}

lemma Top.combine (h : ∀ d ∈ s, Top (M d) r (e d)) (c : D → ℝ) :
    Top (∑ d ∈ s, c d • M d) r ((∑ d ∈ s, (c d)^2) * ∑ d ∈ s, e d) := by
  intro _ _ X hx hn
  rw [Matrix.mul_sum]
  simp only [Matrix.mul_smul]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_smul,Real.norm_eq_abs]
  apply (sum_mul_sq_le_sq_mul_sq s (fun d => |c d|) (fun d => ‖X * M d‖)).trans
  simp only [sq_abs]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun d hd => h d hd X hx hn)
    (sum_nonneg fun _ _ => sq_nonneg _)

lemma encode_combine (μ : Weights W) (ν : Weights V) (s : Finset D)
    (c : D → ℝ) (f : D → W → V → ℝ) :
    encode μ ν (fun w v => ∑ d ∈ s, c d * f d w v) =
      ∑ d ∈ s, c d • encode μ ν (f d) := by
  ext w v
  simp only [encode,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem combine_terms {f : D → W → V → ℝ}
    (h : ∀ d ∈ s, Top (encode μ ν (f d)) r (e d)) (c : D → ℝ) :
    Top (encode μ ν (fun w v => ∑ d ∈ s, c d * f d w v)) r
      ((∑ d ∈ s, (c d)^2) * ∑ d ∈ s, e d) := by
  rw [encode_combine]
  exact Top.combine h c

end Subthree.Frob.Residual.Retain
