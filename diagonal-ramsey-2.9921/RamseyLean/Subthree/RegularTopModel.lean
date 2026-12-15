import Subthree.RegularTopCalculus

/-! Control from the error in the second moment matrix and an operator bound for the model covariance. -/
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

lemma Top.of_right (ht : ∀ {L : Type} [Fintype L] (D : Matrix K L ℝ),
    Op D 1 → ‖D‖^2 ≤ r → ‖Y*D‖^2 ≤ ε) : Top Y r ε := by
  have hh : Top Yᵀ r ε := by
    intro _ _ D hd hn
    have he := ht Dᵀ (hd.transpose zero_le_one)
      (by rwa [Matrix.frobenius_norm_transpose])
    rw [← Matrix.frobenius_norm_transpose,Matrix.transpose_mul,Matrix.transpose_transpose]
    exact he
  rw [← Matrix.transpose_transpose Y]
  intro _ _ D hd hn
  exact Top.transpose hh D hd hn

lemma product_error (X : Matrix I J ℝ) (Y : Matrix J K ℝ) {N : Matrix J J ℝ}
    (ho : Op N b) :
    ‖X*Y‖^2 ≤ ‖Xᵀ*X-N‖*‖Yᵀ*Y‖ + b*‖Y‖^2 := by
  have he := inner_le (Xᵀ*X-N) (Y*Yᵀ)
  rw [inner_sub_left,← move_right N,gram_norm] at he
  have hi := (inner_le (N*Y) Y).trans (mul_le_mul_of_nonneg_right (ho Y) (norm_nonneg _))
  have hc := cross X Yᵀ
  rw [Matrix.transpose_transpose] at hc
  rw [hc]
  linarith only [he,hi]

theorem Top.product (X : Matrix I J ℝ) (Y : Matrix J K ℝ) {N : Matrix J J ℝ}
    (hn : 0 ≤ n) (hb : 0 ≤ b) (ho : Op N b) :
    Top (X*Y) (n^2) ((‖Xᵀ*X-N‖+n*b)*‖Yᵀ*Y‖) := by
  apply Top.of_right
  intro _ _ D hd hs
  have hg := Subthree.Frob.gram_right Y zero_le_one hd
  rw [one_pow,one_mul] at hg
  have hh := Top.right (Top.of_gram Y hn) D hd hs
  rw [Matrix.mul_assoc]
  apply (product_error X (Y*D) ho).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hh hb)).trans_eq (by ring)


end Retain

end Residual

end Subthree.Frob
