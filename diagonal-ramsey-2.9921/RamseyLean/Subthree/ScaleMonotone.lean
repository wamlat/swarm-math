import Subthree.SampleCumulant

/-! A sharp bound on the shifted line, using only a real cumulant. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

open Kernel

def height (x : ℝ) := -Real.log (1-x)-x

variable {c d x : ℝ} {z : ℂ}

lemma height_nn (hx : x ∈ Ico (0:ℝ) 1) : 0 ≤ height x := by
  unfold height
  linarith only [Real.log_le_sub_one_of_pos (sub_pos.mpr hx.2)]

lemma core_at_real (x c v : ℝ) :
    (Kernel.core (x:ℂ) c v).re = v*(x^2/(1-v*c*x)) := by
  have he : Kernel.core (x:ℂ) c v = ((v*(x^2/(1-v*c*x)):ℝ):ℂ) := by simp [Kernel.core,den]
  rw [he,Complex.ofReal_re]

lemma core_real_int (hx : x ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun v => (Kernel.core (x:ℂ) c v).re) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact Complex.continuous_re.comp_continuousOn (core_cont (z := (x:ℂ)) hx hc)

lemma H_real_integral (hx : x ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    (H (x:ℂ) c).re = ∫ v in (0:ℝ)..1, (Kernel.core (x:ℂ) c v).re := by
  rw [H,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  exact (integral_re (core_int hx hc).1).symm

lemma H_scale (hx : x ∈ Ico (0:ℝ) 1) (hc : 0 ≤ c) (hd : d ≤ 1) (he : c ≤ d) :
    (H (x:ℂ) c).re ≤ (H (x:ℂ) d).re := by
  have h₁ : c ∈ Icc (0:ℝ) 1 := ⟨hc,he.trans hd⟩
  have h₂ : d ∈ Icc (0:ℝ) 1 := ⟨hc.trans he,hd⟩
  rw [H_real_integral hx h₁,H_real_integral hx h₂]
  apply intervalIntegral.integral_mono_on zero_le_one (core_real_int hx h₁) (core_real_int hx h₂)
  intro v hv
  rw [core_at_real,core_at_real]
  apply mul_le_mul_of_nonneg_left _ hv.1
  have hp := sub_pos.mpr ((mul_le_of_le_one_left hx.1 (inside hv h₂).2).trans_lt hx.2)
  exact div_le_div_of_nonneg_left (sq_nonneg _) hp (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hv.1) hx.1) _)

theorem height_bound (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    (H z c).re ≤ height z.re := by
  have hv := H_vertical (w := (z.re:ℂ)) hz hc rfl (by simp [sq_nonneg])
  apply (hv.trans (H_scale hz hc.1 le_rfl hc.2)).trans_eq
  rw [H_at_real (x := z.re) (c := 1) hz ⟨zero_le_one,le_rfl⟩]
  simp [height]


end Sampling

end Subthree.Marginal.Extreme
