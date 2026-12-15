import Subthree.ExponentialPiece

/-! Recover the whole gamma cumulant by averaging exponential
remainders. Only elementary exponential integrals are used. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open Turns

variable {z : ℂ} {v c t : ℝ}

instance finite_unit : SFinite unit := by unfold unit; infer_instance
instance finite_ray : SFinite ray := by unfold ray; infer_instance

lemma blend_eq (z : ℂ) (c t v : ℝ) :
    blend z c t v = z*(Complex.exp (-den z (v*c)*t) - Complex.exp ((-1:ℂ)*t)) := by
  have he : -den z (v*c)*t = -(t:ℂ) + z*(↑(c*t):ℂ)*v := by
    unfold den
    push_cast
    ring
  rw [blend,step,Complex.ofReal_exp,Complex.ofReal_neg,he,Complex.exp_add,neg_one_mul]
  ring

lemma blend_int (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Ioc (0:ℝ) 1) :
    Integrable (Function.uncurry (blend z c)) (ray.prod unit) := by
  have ha : Integrable (fun t => exp ((z.re-1)*t)) ray :=
    integrableOn_exp_mul_Ioi (sub_neg.mpr hz.2) 0
  have hi : Integrable (fun _ => 2*‖z‖) unit := integrableOn_const (by simp)
  apply (ha.mul_prod hi).mono' (by unfold Function.uncurry blend step; fun_prop)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae unit_mem,
    Measure.quasiMeasurePreserving_fst.ae on_ray] with x hv ht
  change _ ≤ exp ((z.re-1)*x.1)*(2*‖z‖)
  change ‖blend z c x.1 x.2‖ ≤ _
  rw [blend,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  apply le_trans (mul_le_mul_of_nonneg_left (step_norm hz.1 (mul_pos hc.1 ht) hv) (exp_pos _).le)
  rw [mul_left_comm,mul_comm _ (2*‖z‖)]
  exact mul_le_mul_of_nonneg_left (damped hz.1 hc.2 ht) (by positivity)

lemma blend_ray (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    (∫ t, blend z c t v ∂ray) = (c:ℂ)*core z c v := by
  have h : (-den z (v*c)).re < 0 := by
    rw [Complex.neg_re]
    exact neg_neg_of_pos (den_pos hz (inside hv hc))
  have h' : (-1:ℂ).re < 0 := by simp
  simp_rw [blend_eq]
  unfold ray
  rw [integral_const_mul,integral_sub (integrableOn_exp_mul_complex_Ioi h 0)
    (integrableOn_exp_mul_complex_Ioi h' 0),integral_exp_mul_complex_Ioi h,
    integral_exp_mul_complex_Ioi h']
  have hn := ne hz (inside hv hc)
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq,div_one,core]
  field_simp
  unfold den
  push_cast
  ring

theorem H_average (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Ioc (0:ℝ) 1) :
    (∫ t, (exp (-t):ℂ) * diff z (c*t) ∂ray) = (c:ℂ) * H z c := by
  have h := integral_integral_swap (f := blend z c) (blend_int hz hc)
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [on_ray] with t ht
    simp only [blend,integral_const_mul,step_average z (mul_pos hc.1 ht)]
  rw [H,intervalIntegral.integral_of_le zero_le_one,← integral_const_mul]
  exact integral_congr_ae (unit_mem.mono fun _ hv => blend_ray hz ⟨hc.1.le,hc.2⟩ hv)

end Kernel

end Subthree.Marginal.Extreme
