import Subthree.CubicSplit

/-! Multiply rows by bounded signed weights in the first factor of the mixed Gram product. -/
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

namespace Retain
variable {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {A : Matrix I J ℝ} {Z : Matrix K L ℝ}

def masked (μ : Weights W) (x : W → Vec I) (f : W → ℝ) :=
  (analysis μ fun i => f i • x i)ᵀ

variable {f : W → ℝ}

lemma masked_op (hp : Prior μ x n d b a C) (hf : ∀ i, |f i| ≤ M) :
    Op (masked μ x f) (√(M^2*b/n)) := by
  have hv : Variance μ (fun i => f i • x i) (M^2*b/n) := by
    intro v
    calc
      _ ≤ μ.mean (fun i => M^2 * ⟪x i,v⟫^2) := by
        apply μ.mean_mono
        intro i
        rw [real_inner_smul_left,mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hf i).trans (le_abs_self _))) (sq_nonneg _)
      _ ≤ _ := by
        rw [Weights.mean_scale]
        exact (mul_le_mul_of_nonneg_left (hp.variance v) (sq_nonneg (M:ℝ))).trans_eq (by ring)
  intro _ _ Z
  exact Op.transpose (hv.analysis_op (div_nonneg (mul_nonneg (sq_nonneg _) hp.cost.le)
    hp.power.le)) (Real.sqrt_nonneg _) Z

lemma masked_norm (hp : Prior μ x n d b a C) (hf : ∀ i, |f i| ≤ M) :
    ‖masked μ x f‖^2 ≤ M^2*d*n := by
  rw [masked,Matrix.frobenius_norm_transpose,analysis_norm,mul_assoc]
  apply μ.mean_le
  intro i
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_mul (sq_le_sq.mpr ((hf i).trans (le_abs_self _))) (hp.size i)
    (sq_nonneg _) (sq_nonneg _)

lemma masked_cross (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (f : W → ℝ) :
    ‖masked μ x f * analysis μ y‖^2 =
      μ.avg (fun i j => f i * f j * kernel x i j * kernel y i j) := by
  rw [← Matrix.transpose_transpose (analysis μ y),cross,masked,Matrix.transpose_transpose,
    Matrix.transpose_transpose,analysis_left,analysis_left,encode_inner,Weights.avg_rows]
  simp only [kernel,real_inner_smul_left,real_inner_smul_right,mul_assoc]
  congr 1
  funext i
  congr 1
  funext j
  rw [mul_left_comm]

end Retain

end Residual

end Subthree.Frob
