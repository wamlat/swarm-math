import Subthree.PolarRetention

/-! Control a rectangular product by the part of the column Gram matrix seen by a bounded test. -/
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

lemma Top.test (h : Top Y r ε) (hb : 0 < b) (hx : Op X b)
    (hn : ‖X‖^2 ≤ b^2*r) : ‖X*Y‖^2 ≤ b^2*ε := by
  have ha : Op (b⁻¹ • X) 1 := by
    have hp : Op _ _ := Op.smul hx b⁻¹
    rwa [abs_of_pos (inv_pos.mpr hb),inv_mul_cancel₀ hb.ne'] at hp
  have ht := h _ ha
  rw [Matrix.smul_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),mul_pow,
    inv_pow,inv_mul_le_iff₀ (by positivity),norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hb),mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity)] at ht
  exact ht hn

lemma Top.gram_product (h : Top (Yᵀ*Y) r ε) (hb : 0 < b) (hx : Op X b)
    (hn : ‖X‖^2 ≤ b^2*r) : ‖X*Y‖^4 ≤ ‖X‖^2 * (b^2*ε) := by
  obtain ⟨P,hp,he⟩ := turn Y
  have hX : Op (X*P) b := by
    intro _ _ Z
    simpa only [mul_one] using Op.trans hx hb.le hp Z
  have ht := (Op.right hp zero_le_one X).trans_eq (one_mul _)
  have hs := h.test hb hX ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hn)
  rw [show (4 : ℕ) = 2*2 by decide,pow_mul,he]
  have hh : ‖X*P*Yᵀ‖^2 ≤ ‖X‖*‖X*P*(Yᵀ*Y)‖ := by
    rw [square_right,Matrix.transpose_transpose]
    exact (inner_le _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  apply (pow_le_pow_left₀ (sq_nonneg _) hh 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

end Retain

end Residual

end Subthree.Frob
