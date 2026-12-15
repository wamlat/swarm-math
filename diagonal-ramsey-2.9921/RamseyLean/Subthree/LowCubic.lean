import Subthree.TestGram

/-! A rank test on the quadratic features controls their low spectral part against a rectangular test. -/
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

variable [DecidableEq I] [DecidableEq W] {F : Matrix J W ℝ} {ρ : ℝ}
open Band

lemma low_square (μ : Weights W) (x : W → Vec I) (δ : ℝ) :
    (Quad.features μ x x * (low μ x δ)ᵀ)ᵀ * (Quad.features μ x x * (low μ x δ)ᵀ) =
      tailMatrix μ x δ := by
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,← low_covariance,secondMoment]
  simp only [Matrix.mul_assoc]

lemma low_cubic (hn : 0 < n) (hb : 0 < b) (ht : RankTest μ x n (d/b) δ ρ)
    (hop : Op F (√(b/n))) (hf : ‖F‖^2 ≤ d*n) (hr : 0 ≤ ρ) :
    ‖F * (Quad.features μ x x * (low μ x δ)ᵀ)‖^4 ≤ d*b*ρ := by
  have h : Top _ (d/b*n^2) ρ := @ht
  rw [← low_square] at h
  have hs := div_pos hb hn
  have hu := h.gram_product (Real.sqrt_pos.mpr hs) hop
    (hf.trans_eq (by rw [Real.sq_sqrt hs.le]; field_simp))
  rw [Real.sq_sqrt hs.le] at hu
  exact (hu.trans (mul_le_mul_of_nonneg_right hf (by positivity))).trans_eq (by field_simp)

end Retain

end Residual

end Subthree.Frob
