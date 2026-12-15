import Subthree.ShiftRemainder

/-! Exchange the scale average and the Fourier integral. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open Turns


def coupled (s : ℝ) (A : ℝ → ℂ) (c u t : ℝ) :=
  A u * ((exp (-t):ℂ) * diff (line s u) (c*t))

namespace Signal
variable {s c : ℝ} {A : ℝ → ℂ} (h : Signal s A)
include h

lemma coupled_bound (hc : c ∈ Ioc (0:ℝ) 1) (u : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖coupled s A c u t‖ ≤ 2*‖A u * line s u‖ * exp ((base s-1)*t) := by
  have he := diff_norm (strip h.valid u).1 (mul_pos hc.1 ht)
  rw [line_re] at he
  have hh := damped (strip h.valid u).1 hc.2 ht
  rw [line_re] at hh
  rw [coupled,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,norm_mul]
  calc
    _ ≤ ‖A u‖ * (exp (-t)*(2*‖line s u‖*exp (base s*(c*t)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (exp_pos _).le) (norm_nonneg _)
    _ = 2*(‖A u‖*‖line s u‖) * (exp (-t)*exp (base s*(c*t))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

lemma coupled_int (hc : c ∈ Ioc (0:ℝ) 1) :
    Integrable (Function.uncurry (coupled s A c)) (volume.prod ray) := by
  have ha : Integrable (fun u => 2*‖A u * line s u‖) := by
    simpa only [pow_one] using (h.moment 1).norm.const_mul 2
  have hb : Integrable (fun t => exp ((base s-1)*t)) ray :=
    integrableOn_exp_mul_Ioi (sub_neg.mpr (base_range h.valid).2) 0
  have hm := h.cont.measurable
  apply (ha.mul_prod hb).mono'
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry coupled diff line
    fun_prop
  exact (Measure.quasiMeasurePreserving_snd.ae on_ray).mono fun x ht =>
    h.coupled_bound hc x.1 ht

lemma inner_s (hc : c ∈ Ioc (0:ℝ) 1) (u : ℝ) :
    (∫ t, coupled s A c u t ∂ray) = (c:ℂ)*(A u*H (line s u) c) := by
  unfold coupled
  rw [integral_const_mul,H_average (strip h.valid u) hc,mul_left_comm]

lemma inner_t (hc : c ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    (∫ u, coupled s A c u t).re = c * h.curve.piece c t := by
  have he (u) : coupled s A c u t = (exp (-t):ℂ) * (A u * diff (line s u) (c*t)) := mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_const_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    h.curve_diff,Curve.piece,mul_div_cancel₀ _ hc.1.ne']

theorem average (hc : c ∈ Ioc (0:ℝ) 1) : withH s A c = h.curve.average c := by
  have hI := h.coupled_int hc
  have hh := integral_integral_swap (f := coupled s A c) hI
  have hi : Integrable (fun t => ∫ u, coupled s A c u t) ray := hI.integral_prod_right
  have hr : (∫ t, (∫ u, coupled s A c u t).re ∂ray) =
      (∫ t, ∫ u, coupled s A c u t ∂volume ∂ray).re := integral_re hi
  rw [← hh] at hr
  simp_rw [h.inner_t hc,h.inner_s hc] at hr
  rw [integral_const_mul,integral_const_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at hr
  exact mul_left_cancel₀ hc.1.ne' hr.symm

end Signal

end Kernel

end Subthree.Marginal.Extreme
