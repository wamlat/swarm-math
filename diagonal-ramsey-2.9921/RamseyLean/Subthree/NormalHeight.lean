import Subthree.NormalBracket

/-! Turn the lower bracket on the absolute quantile into a density bound. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

open Set

lemma normal_sq (z : ℝ) :
    (Normal.D z)^2 * (4*(exp (z^2)*factor 1)) = 1 := by
  have h : (exp (-(z^2)/2))^2 * exp (z^2) = 1 := by
    rw [sq,← exp_add,← exp_add,show -(z^2)/2 + -(z^2)/2 + z^2 = 0 by ring,exp_zero]
  have he : Normal.D z = (√(2*π))⁻¹ * exp (-(z^2)/2) := by
    simp [Normal.D,ProbabilityTheory.gaussianPDFReal]
  rw [he,mul_pow,inv_pow,sq_sqrt (by positivity),factor_one]
  calc
    _ = ((2*π)⁻¹ * (2*π)) * ((exp (-(z^2)/2))^2 * exp (z^2)) := by ring
    _ = 1 := by rw [h,mul_one,inv_mul_cancel₀ (by positivity)]

lemma height_value {p : Q} {l y : ℕ} (hp : p.v ∈ Ioo (0:ℝ) 1)
    (hl : grid l ≤ |Normal.z p.v|) (hy : height l y = true) :
    normalBell.ϕ p.v ≤ val y := by
  have hs := pow_le_pow_left₀ (grid_nn _) hl 2
  rw [grid_sq,sq_abs] at hs
  have hf := (factor_floor 1 (l^2)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hs) (factor_pos 1).le) (sq_nonneg _))
  simp only [height,decide_eq_true_eq] at hy
  have hr : (E:ℝ)^4 ≤ 4*(lowerFactor 1 (l^2):ℝ)*y^2 := by exact_mod_cast hy
  have hg := hr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg _))
  change Normal.phi p.v ≤ _
  rw [Normal.val hp]
  apply le_of_sq_le_sq _ (nn _)
  have h := mul_pos (by norm_num : (0:ℝ) < 4) (mul_pos (exp_pos ((Normal.z p.v)^2)) (factor_pos 1))
  rw [← mul_le_mul_iff_left₀ h,normal_sq,val,div_pow,div_mul_eq_mul_div,le_div_iff₀
    (sq_pos_of_pos base),one_mul,← mul_le_mul_iff_right₀ (sq_pos_of_pos base)]
  convert hg using 1 <;> ring

end Enclose
end Subthree.Regular
