import Subthree.RegularTop

/-! The test bounds are stable under sums and scalar multiplication and imply operator control. -/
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

variable {Y' : Matrix J K ℝ}

lemma Top.add (h : Top Y r ε) (h' : Top Y' r δ) : Top (Y+Y') r (2*(ε+δ)) := by
  intro _ _ D hd hn
  rw [Matrix.mul_add]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith only [h D hd hn,h' D hd hn,sq_nonneg (‖D*Y‖-‖D*Y'‖)]

lemma Top.smul (h : Top Y r ε) (t : ℝ) : Top (t • Y) r (t^2*ε) := by
  intro _ _ D hd hn
  rw [Matrix.mul_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_left (h D hd hn) (sq_nonneg _)

lemma Top.sub (h : Top Y r ε) (h' : Top Y' r δ) : Top (Y-Y') r (2*(ε+δ)) := by
  intro _ _ D hd hn
  simpa only [neg_one_smul,neg_sq,one_pow,one_mul,← sub_eq_add_neg] using
    h.add (h'.smul (-1)) D hd hn

lemma Top.op (h : Top Y r ε) (hr : 1 ≤ r) (he : 0 ≤ ε) : Op Y (√ε) := by
  apply op_of_cols (sqrt_nonneg _)
  intro y
  rcases (norm_nonneg y).eq_or_lt with hz|hp
  · rw [norm_eq_zero.mp hz.symm]
    simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt he,mul_comm ε]
  exact h.right_test hp (op_of_frob y) (le_mul_of_one_le_right (sq_nonneg _) hr)

lemma Top.mul_left (h : Top Y r ε) (hx : Op X b) (hb : 0 < b) :
    Top (X*Y) r (b^2*ε) := by
  intro _ _ D hd hn
  rw [← Matrix.mul_assoc]
  apply h.test hb
  · intro _ _ W
    simpa only [one_mul] using hd.trans zero_le_one hx W
  apply (pow_le_pow_left₀ (norm_nonneg _) (hx.right hb.le D) 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)


end Retain

end Residual

end Subthree.Frob
