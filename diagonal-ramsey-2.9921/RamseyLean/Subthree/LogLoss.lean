import Subthree.RefinedBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The loss in the real cumulant from a nonzero imaginary part,
with a continuous formula at zero scale. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

def loss (x c : ℝ) :=
  if c = 0 then x/2 else Real.log (1+c^2*x)/(2*c^2)

def tiltSq (z : ℂ) (c : ℝ) := z.im^2/(1-c*z.re)^2

variable {x y c d : ℝ} {z : ℂ}

lemma loss_upper (hx : 0 ≤ x) (c : ℝ) : loss x c ≤ x/2 := by
  unfold loss
  split
  · exact le_rfl
  rename_i hn
  rw [div_le_iff₀ (by positivity : 0 < 2*c^2)]
  linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+c^2*x)]

lemma loss_mono (hx : 0 ≤ x) (h : x ≤ y) (c : ℝ) : loss x c ≤ loss y c := by
  unfold loss
  split
  · exact div_le_div_of_nonneg_right h (by norm_num)
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left h
      (sq_nonneg _)) _)) (by positivity)

lemma loss_scale (hx : 0 ≤ x) (hc : 0 ≤ c) (h : c ≤ d) : loss x d ≤ loss x c := by
  by_cases hn : c = 0
  · rw [hn,show loss x 0 = x/2 by simp [loss]]
    exact loss_upper hx _
  have hp := lt_of_le_of_ne hc (Ne.symm hn)
  have hd := hp.trans_le h
  let t := c^2/d^2
  have hl : 0 ≤ t := by unfold t; positivity
  have hg : t ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_left₀ hc h 2)
  have he := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Set.Ioi (0:ℝ) from (zero_lt_one : (0:ℝ) < 1))
    (show 1+d^2*x ∈ Set.Ioi (0:ℝ) by rw [Set.mem_Ioi]; positivity)
    (sub_nonneg.mpr hg) hl (sub_add_cancel 1 t)
  simp only [smul_eq_mul,Real.log_one,mul_zero,zero_add] at he
  have heq : (1-t)*1+t*(1+d^2*x) = 1+c^2*x := by unfold t; field_simp; ring
  rw [heq] at he
  unfold t at he
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < d^2)] at he
  rw [loss,ite_eq_right hd.ne',loss,ite_eq_right hn,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he]

lemma tilt_nonneg (z : ℂ) (c : ℝ) : 0 ≤ tiltSq z c := by unfold tiltSq; positivity

lemma tilt_mono (hz : z.re ∈ Ico (0:ℝ) 1) (h : c ≤ d) (hd : d ≤ 1) :
    tiltSq z c ≤ tiltSq z d := by
  have hp := sub_pos.mpr ((mul_le_of_le_one_left hz.1 hd).trans_lt hz.2)
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hp)
    (pow_le_pow_left₀ hp.le (sub_le_sub_left (mul_le_mul_of_nonneg_right h hz.1) _) _)


end Cells

end Sampling

end Subthree.Marginal.Extreme
