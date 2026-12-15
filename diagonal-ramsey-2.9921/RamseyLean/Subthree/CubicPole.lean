import Subthree.CubicWeight

/-! Partial fractions for one extra exponential factor. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

variable {p s : ℝ}

lemma rate_sub (hp : 1/2 < p) : (p:ℂ) - radius ≠ 0 := by
  simpa [radius] using Complex.ofReal_ne_zero.mpr (sub_pos.mpr hp).ne'

lemma rate_add (hp : 1/2 < p) : (p:ℂ) + radius ≠ 0 := by
  simpa [radius] using Complex.ofReal_ne_zero.mpr (show p+1/2≠0 by linarith)

def residue (s p : ℝ) :=
  -(Kernel.base s + (1-s)*p)^3 / ((p-1/2)*(p+1/2))

lemma left_coef (hs : s ∈ Ico (0:ℝ) 1) (hp : 1/2 < p) :
    residue s p ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg
  · exact neg_nonpos.mpr (pow_nonneg (add_nonneg (Kernel.base_range hs).1
      (mul_nonneg (sub_nonneg.mpr hs.2.le) (rate_pos hp).le)) _)
  exact mul_nonneg (sub_nonneg.mpr hp.le) (by linarith)

lemma right_coef (hs : s ∈ Ico (0:ℝ) 1) (hp : 1/2 < p) :
    0 ≤ s^3 / (p-1/2) + residue s (-p) := by
  have he : Kernel.base s + (1-s)*(-p) ≤ s := by
    unfold Kernel.base
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2.le) (sub_nonneg.mpr hp.le)]
  have hu : (Kernel.base s + (1-s)*(-p))^3 ≤ s^3*(p+1/2) := by
    apply le_trans _ (le_mul_of_one_le_right (pow_nonneg hs.1 3) (by linarith : 1 ≤ p+1/2))
    exact (show Odd (3:ℕ) from ⟨1,rfl⟩).pow_le_pow.mpr he
  rw [residue,show (-p-1/2)*(-p+1/2) = (p-1/2)*(p+1/2) by ring,neg_div,← sub_eq_add_neg]
  exact sub_nonneg.mpr (by
    rw [div_le_div_iff₀ (mul_pos (sub_pos.mpr hp) (by linarith)) (sub_pos.mpr hp)]
    nlinarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hp.le)])

set_option maxHeartbeats 1000000 in
lemma left_fraction (s : ℝ) (hp : 1/2 < p) (u : ℝ) :
    raw s u / ((p:ℂ)-freq u) = (((1-s)^3:ℝ):ℂ) - ((0:ℝ):ℂ)*freq u +
      encode (halves p (1/(p-1/2)) (s^3/(p+1/2)) (residue s p) 0) u := by
  rw [raw_eq,encode_halves hp,residue,Kernel.base]
  push_cast
  simp only [zero_div,add_zero,zero_mul,sub_zero]
  rw [← radius_eq]
  field_simp [rate_add hp,rate_sub hp,low_sub u,low_add u,ne_sub (rate_pos hp) u]
  unfold radius
  ring

set_option maxHeartbeats 1000000 in
lemma right_fraction (s : ℝ) (hp : 1/2 < p) (u : ℝ) :
    raw s u / ((p:ℂ)+freq u) = ((-((1-s)^3):ℝ):ℂ) - ((0:ℝ):ℂ)*freq u +
      encode (halves p (1/(p+1/2)) (s^3/(p-1/2)) 0 (residue s (-p))) u := by
  rw [raw_eq,encode_halves hp,residue,Kernel.base,
    show (-p-1/2)*(-p+1/2) = (p-1/2)*(p+1/2) by ring]
  push_cast
  simp only [zero_div,add_zero,zero_mul,sub_zero]
  rw [← radius_eq]
  field_simp [rate_add hp,rate_sub hp,low_sub u,low_add u,ne_add (rate_pos hp) u]
  unfold radius
  ring


end Inverse

end Subthree.Marginal.Extreme
