import Subthree.WeightRatio

/-! Bound both sources of error in the weight and record that
the rounded multiplier is at most one. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

namespace Vertex

namespace Weight

lemma pi_pos' : 0 < val piLo := lt_of_lt_of_le (by norm_num) pi_bounds.1
lemma denom (h k : ℕ) : 0 < piLo*index h k :=
  Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) (index_lb h k))

lemma pi_error {h : ℕ} (hh : h ≤ 150) (k : ℕ) :
    |trueVal h k - mass h k / val piLo| ≤ 1/10^20 := by
  obtain ⟨hp,hq,hr⟩ := pi_bounds
  have ht := mass_mem hh k
  have hl : 1 ≤ val piLo*π :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hp]) (by linarith [Real.pi_gt_three])
  rw [weight_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (div_le_div_of_nonneg_left ht.1 pi_pos' hq)),div_sub_div _ _ pi_pos'.ne' Real.pi_pos.ne',
    mul_comm (val piLo) (mass h k),← mul_sub]
  apply (div_le_self (mul_nonneg ht.1 (sub_nonneg.mpr hq)) hl).trans
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hq) ht.2).trans (by linarith only [hr])

lemma code_le {h : ℕ} (hh : h ≤ 150) (k : ℕ) : val (code h k) ≤ 1 := by
  have ht := chop_lo (1000*h*D) (denom h k)
  rw [ratio_eq] at ht
  exact ht.trans ((div_le_one pi_pos').mpr
    ((mass_mem hh k).2.trans (le_trans (by norm_num) pi_bounds.1)))

theorem weight_error {h : ℕ} (hh : h ≤ 150) (k : ℕ) :
    |trueVal h k - val (code h k)| ≤ 1/10^18 := by
  have ht := chop_error (1000*h*D) (denom h k)
  rw [ratio_eq] at ht
  apply (abs_sub_le _ (mass h k / val piLo) _).trans
  exact (add_le_add (pi_error hh k) ht).trans (by norm_num [D])

end Weight

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
