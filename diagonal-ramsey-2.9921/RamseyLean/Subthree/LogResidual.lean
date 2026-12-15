import Subthree.BlockBridge

/-! On a right half-plane an approximate complex logarithm can
be checked by a forward exponential and a residual bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

variable {z w u : ℂ} {α δ : ℝ}

lemma segment_re (hz : α ≤ z.re) (hw : α ≤ w.re) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    α ≤ (z+(t:ℂ)*(w-z)).re := by
  rw [show z+(t:ℂ)*(w-z) = chord t z w by rw [← chord_sub]; ring,chord_re]
  exact le_blend ht hz hw

lemma log_lip (ha : 0 < α) (hz : α ≤ z.re) (hw : α ≤ w.re) :
    ‖Complex.log w - Complex.log z‖ ≤ α⁻¹*‖w-z‖ := by
  let f := fun t : ℝ => z+(t:ℂ)*(w-z)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t => Complex.log (f t)) ((w-z)/f t) t := by
    have hs : f t ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (ha.trans_le (segment_re hz hw ht)))
    simpa only [f,one_mul] using!
      ((((hasDerivAt_id' (t:ℂ)).mul_const (w-z)).const_add z).clog hs).comp_ofReal
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hd t ht).hasDerivWithinAt) (C := α⁻¹*‖w-z‖) (fun t ht => by
      have hp : α ≤ ‖f t‖ := (segment_re hz hw (Ico_subset_Icc_self ht)).trans
        ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [norm_div,div_eq_mul_inv,mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ ha hp) (norm_nonneg _))
  simpa [f] using he

theorem log_bound (hz : 1/8 ≤ z.re) (hw : |w.im| ≤ 2)
    (he : ‖Complex.exp w-z‖ ≤ δ) (hd : δ ≤ 1/16) :
    ‖Complex.log z - w‖ ≤ 16*δ := by
  have hr : 1/16 ≤ (Complex.exp w).re := by
    have hm := (Complex.abs_re_le_norm _).trans he
    rw [Complex.sub_re] at hm
    linarith only [hd,hz,(abs_le.mp hm).1]
  have hl := log_lip (show (0:ℝ) < 1/16 by norm_num) hr (show
    (1:ℝ)/16 ≤ z.re by linarith)
  rw [Complex.log_exp (by linarith [(abs_le.mp hw).1,Real.pi_gt_three])
    (by linarith [(abs_le.mp hw).2,Real.pi_gt_three]),norm_sub_rev z] at hl
  linarith only [hl,he]

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
