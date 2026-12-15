import Subthree.FirstLength

/-! Moments of a bounded linear image follow by homogeneity and the positive Gram order. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

lemma image_moment {A : Matrix J I ℝ} (ha : Op A K₁) (hk : 0 < K₁)
    (μ : Weights W) (x : W → Vec I) (p : ℕ) :
    gramMoment μ (projectRows A x) p ≤ (K₁^2)^p * gramMoment μ x p := by
  let H := K₁⁻¹ • A
  have hH : Op H 1 := by
    intro L _ X
    simpa only [H,abs_of_pos (inv_pos.mpr hk),inv_mul_cancel₀ hk.ne'] using
      Op.smul ha K₁⁻¹ X
  have hh : K₁ • H = A := smul_inv_smul₀ hk.ne' _
  conv_lhs => rw [← hh]
  have he (i j : W) : kernel (projectRows (K₁ • H) x) i j =
      K₁^2 * kernel (projectRows H x) i j := by
    simp only [kernel,projectRows,Matrix.smul_mul,real_inner_smul_left,real_inner_smul_right,
      sq,mul_assoc]
  simp only [gramMoment,he,mul_pow,Weights.avg_scale]
  exact mul_le_mul_of_nonneg_left (compressed_moments hH μ x p) (by positivity)

lemma product_moment (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (p : ℕ) :
    gramMoment μ (productRows x y) p ≤ gramMoment μ x (2*p) + gramMoment μ y (2*p) := by
  rw [gramMoment,gramMoment,gramMoment,← Weights.avg_add]
  apply μ.avg_mono
  intro i j
  rw [product_kernel,mul_pow,Nat.mul_comm 2,pow_mul,pow_mul]
  nlinarith only [sq_nonneg (kernel x i j ^ p - kernel y i j ^ p),
    sq_nonneg (kernel x i j ^ p),sq_nonneg (kernel y i j ^ p)]

end Localize

end Residual

end Subthree.Frob
