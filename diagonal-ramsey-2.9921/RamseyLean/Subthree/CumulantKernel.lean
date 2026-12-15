import Subthree.SpectralExtreme
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! An integral for the centred gamma cumulant per unit variance,
continuous through the Gaussian case. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel


def den (z : ℂ) (a : ℝ) := 1 - (a:ℂ)*z
def core (z : ℂ) (c v : ℝ) := (v:ℂ)*(z^2 / den z (v*c))
def H (z : ℂ) (c : ℝ) := ∫ v in (0:ℝ)..1, core z c v

variable {z : ℂ} {a c v : ℝ}

lemma inside (hv : v ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) : v*c ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hv.1 hc.1,(mul_le_of_le_one_right hv.1 hc.2).trans hv.2⟩

lemma rd (z : ℂ) (a : ℝ) : (den z a).re = 1-a*z.re := by simp [den]
lemma iden (z : ℂ) (a : ℝ) : (den z a).im = -(a*z.im) := by simp [den]

lemma lower (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    1-z.re ≤ (den z a).re := by
  rw [rd]
  exact sub_le_sub_left (mul_le_of_le_one_left hz.1 ha.2) 1

lemma den_pos (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    0 < (den z a).re := (sub_pos.mpr hz.2).trans_le (lower hz ha)

lemma ne (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    den z a ≠ 0 := fun h => (den_pos hz ha).ne' (by rw [h,Complex.zero_re])

lemma core_norm (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) : ‖core z c v‖ ≤ ‖z‖^2/(1-z.re) := by
  rw [core,norm_mul,Complex.norm_real,Real.norm_of_nonneg hv.1,norm_div,norm_pow]
  have h := (lower hz (inside hv hc)).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  exact (mul_le_of_le_one_left (by positivity) hv.2).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hz.2) h)

lemma main_real (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    (z^2 / den z a).re ≤ z.re^2/(1-z.re) := by
  have hd := den_pos hz ha
  have hs := Complex.normSq_pos.mpr (ne hz ha)
  have he : (z^2).re*(den z a).re + (z^2).im*(den z a).im =
      z.re^2*(den z a).re - z.im^2*(1+a*z.re) := by
    rw [sq,Complex.mul_re,Complex.mul_im,rd,iden]
    ring
  rw [Complex.div_re,← add_div,he,div_le_div_iff₀ hs (sub_pos.mpr hz.2)]
  have hh : (den z a).re*(1-z.re) ≤ Complex.normSq (den z a) := by
    rw [Complex.normSq_apply]
    exact (mul_le_mul_of_nonneg_left (lower hz ha) hd.le).trans
      (le_add_of_nonneg_right (mul_self_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_self _
    (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (mul_nonneg ha.1 hz.1)))) (sub_nonneg.mpr hz.2.le))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

lemma core_real (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) : (core z c v).re ≤ z.re^2/(1-z.re) := by
  rw [core,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact (mul_le_mul_of_nonneg_left (main_real hz (inside hv hc)) hv.1).trans
    (mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hz.2.le)) hv.2)

end Kernel

end Subthree.Marginal.Extreme
