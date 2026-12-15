import Subthree.LogLoss

/-! A bound on the modulus of an exponential over a scale interval,
retaining the decay along the vertical line. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

variable {z : ℂ} {c : ℝ}

lemma log_den (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    Real.log ‖den z c‖ = Real.log (1-c*z.re) + Real.log (1+c^2*tiltSq z c)/2 := by
  have hp := sub_pos.mpr ((mul_le_of_le_one_left hz.1 hc.2).trans_lt hz.2)
  have ht := tilt_nonneg z c
  have he : ‖den z c‖^2 = (1-c*z.re)^2 * (1+c^2*tiltSq z c) := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,rd,iden]
    unfold tiltSq
    field_simp
  have h := congrArg Real.log he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith only [h]

lemma H_re_loss (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    (H z c).re = (H (z.re:ℂ) c).re - loss (tiltSq z c) c := by
  by_cases hn : c = 0
  · rw [hn,H_re_zero,H_re_zero]
    simp [loss,tiltSq]
    ring
  rw [H_re_nonzero hz hc hn,H_at_real (x := z.re) hz hc,ite_eq_right hn,log_den hz hc,
    loss,ite_eq_right hn]
  field_simp
  ring

def Span.P (s : Span) (z : ℂ) :=
  (H (z.re:ℂ) s.d).re - loss (tiltSq z s.c) s.d

lemma Span.P_ok (s : Span) (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ s.region) :
    (H z c).re ≤ s.P z := by
  have ha := s.subset hc
  rw [H_re_loss hz ha,Span.P]
  exact sub_le_sub (H_scale hz ha.1 s.high hc.2)
    ((loss_scale (tilt_nonneg z s.c) ha.1 hc.2).trans
    (loss_mono (tilt_nonneg z s.c) (tilt_mono hz hc.1 ha.2) c))

end Cells

end Sampling

end Subthree.Marginal.Extreme
