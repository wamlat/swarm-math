import Subthree.GraphNormalMixture

/-! Section 26. Control on all column tests with bounded operator and Frobenius norms. -/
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

lemma Top.mono (h : Top Y r ε) (hr : s ≤ r) (he : ε ≤ δ) : Top Y s δ := by
  intro _ _ D hd hn
  exact (h D hd (hn.trans hr)).trans he

lemma Top.right (h : Top Y r ε) (D : Matrix K L ℝ) (hd : Op D 1) (hn : ‖D‖^2 ≤ r) :
    ‖Y*D‖^2 ≤ ε := by
  have he := h.transpose Dᵀ (hd.transpose zero_le_one)
    (by rwa [Matrix.frobenius_norm_transpose])
  rwa [← Matrix.transpose_mul,Matrix.frobenius_norm_transpose] at he

lemma Top.right_test (h : Top Y r ε) (hb : 0 < b) (hz : Op Z b) (hn : ‖Z‖^2 ≤ b^2*r) :
    ‖Y*Z‖^2 ≤ b^2*ε := by
  have he := Top.test (Y := Yᵀ) h.transpose hb (hz.transpose hb.le)
    (by rwa [Matrix.frobenius_norm_transpose])
  rwa [← Matrix.transpose_mul,Matrix.frobenius_norm_transpose] at he

lemma Top.of_norm (h : ‖Y‖^2 ≤ ε) (r : ℝ) : Top Y r ε := by
  intro _ _ D hd _
  exact (pow_le_pow_left₀ (norm_nonneg _) ((hd Y).trans_eq (one_mul _)) 2).trans h

theorem Top.of_gram (Y : Matrix J K ℝ) (hn : 0 ≤ n) :
    Top Y (n^2) (n*‖Yᵀ*Y‖) := by
  intro _ _ D hd hs
  have he : ‖Dᵀ*D‖ ≤ n := by
    apply ((hd.transpose zero_le_one D).trans_eq (one_mul _)).trans
    exact le_of_sq_le_sq hs hn
  have hh := cross_bound D Yᵀ
  rw [Matrix.transpose_transpose,gram_norm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))


end Retain

end Residual

end Subthree.Frob
