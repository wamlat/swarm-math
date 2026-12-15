import Subthree.Trapezoid

/-! Monotonicity of the modulus along each vertical ray, including
zero scale. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

open Kernel
variable {z w : ℂ} {c x : ℝ}

lemma H_re_zero (z : ℂ) : (H z 0).re = (z.re^2 - z.im^2)/2 := by
  rw [H_zero,Complex.div_ofNat_re,sq,Complex.mul_re]
  ring

lemma H_re_nonzero (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) (hn : c ≠ 0) :
    (H z c).re = (-Real.log ‖den z c‖ - c*z.re)/c^2 := by
  rw [H_log hz hc hn,← Complex.ofReal_pow,Complex.div_ofReal_re,Complex.sub_re,
    Complex.neg_re,Complex.log_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,sub_zero,den]

lemma H_vertical (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (he : z.re = w.re) (hm : w.im^2 ≤ z.im^2) : (H z c).re ≤ (H w c).re := by
  by_cases hn : c = 0
  · rw [hn,H_re_zero,H_re_zero,he]
    linarith
  have hw : w.re ∈ Ico (0:ℝ) 1 := he ▸ hz
  have hd : ‖den w c‖ ≤ ‖den z c‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.normSq_apply,rd,rd,iden,iden,he]
    nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg c)]
  rw [H_re_nonzero hz hc hn,H_re_nonzero hw hc hn,he]
  have hh := Real.log_le_log (norm_pos_iff.mpr (Kernel.ne hw hc)) hd
  exact div_le_div_of_nonneg_right (by linarith only [hh]) (sq_nonneg _)

lemma H_at_real (hx : x ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    (H (x:ℂ) c).re = if c = 0 then x^2/2 else (-Real.log (1-c*x)-c*x)/c^2 := by
  split_ifs with hn
  · rw [hn,H_re_zero]
    simp
  have he : den (x:ℂ) c = ((1-c*x:ℝ):ℂ) := by simp [den]
  have hh : 0 < 1-c*x := sub_pos.mpr ((mul_le_of_le_one_left hx.1 hc.2).trans_lt hx.2)
  rw [H_re_nonzero (show (x:ℂ).re ∈ Ico (0:ℝ) 1 from hx) hc hn,he,
    Complex.norm_real,Real.norm_of_nonneg hh.le,Complex.ofReal_re]


end Sampling

end Subthree.Marginal.Extreme
