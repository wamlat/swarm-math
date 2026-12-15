import Subthree.SampleDensity

/-! Explicit estimates for the two boundary masses. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

open Kernel
variable {t y s : ℝ} (p : Form) {d e : Data} {W V : ℝ}

lemma shift_in (ht : |t| < 1/2) (hy : y ∈ uIcc 0 t) : |y| < 1/2 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp ht
  rcases Set.mem_uIcc.mp hy with g|g <;>
    exact abs_lt.mpr ⟨by linarith [g.1],by linarith [g.2]⟩

lemma height_cont {z : ℝ} (hz : z < 1) : ContinuousAt height z :=
  ((Real.continuousAt_log (sub_pos.mpr hz).ne').comp
    (continuousAt_const.sub continuousAt_id)).neg.sub continuousAt_id

lemma major_cont (W V : ℝ) (hy : |y| < 1/2) : ContinuousAt (major p W V) y := by
  have hs : ContinuousAt (fun u => height (realPart p.s u)) y :=
    (height_cont (realPart_mem p.hs hy).2).comp
      (show ContinuousAt (realPart p.s) y by unfold realPart; fun_prop)
  have ht : ContinuousAt (fun u => height (realPart p.t (-u))) y := by
    let f := fun u => realPart p.t (-u)
    have hf : ContinuousAt height (f y) :=
      height_cont (realPart_mem p.ht (y := -y) (by simpa using hy)).2
    exact hf.comp (show ContinuousAt f y by unfold f realPart; fun_prop)
  exact ((continuousAt_const.mul hs).add (continuousAt_const.mul ht)).add (by fun_prop)

lemma border_cont (W V : ℝ) (ht : |t| < 1/2) :
    ContinuousOn (border p W V) (uIcc 0 t) := by
  intro y hy
  have hh := shift_in ht hy
  have he : ContinuousAt (border p W V) y := ContinuousAt.div
    (Real.continuous_exp.continuousAt.comp (major_cont p W V hh))
    (show ContinuousAt margin y by unfold margin; fun_prop) (margin_pos hh).ne'
  exact he.continuousWithinAt

lemma density_band (hd : d.Fits W) (he : e.Fits V) (ht : |t| < 1/2) :
    BandBound (density p d e) t := by
  obtain ⟨y,_,hm⟩ := isCompact_uIcc.exists_isMaxOn ⟨0,left_mem_uIcc⟩ (border_cont p W V ht)
  refine ⟨fun _ hz => density_diff p hd he (shift_in ht hz),(2*π)⁻¹*border p W V y,?_⟩
  intro z hz
  exact (density_bound p hd he (shift_in ht hz)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm hz) (by positivity))
      (weight_pos _).le)

lemma density_mass (hd : d.Fits W) (he : e.Fits V) (ht : |t| < 1/2) :
    mass (density p d e) t ≤ border p W V t := by
  have hi := (density_band p hd he ht).int right_mem_uIcc
  apply le_trans (b := ∫ x, ((2*π)⁻¹ * border p W V t) * weight x)
  · apply integral_mono hi.norm (weight_int.const_mul _)
    intro x
    simpa only [translate,re_point,im_point] using density_bound p hd he
      (z := (x:ℂ)+t*Complex.I) (by rwa [im_point])
  rw [integral_const_mul,mass_weight]
  exact le_of_eq (by field_simp)

lemma density_objective (hd : d.Fits W) (he : e.Fits V) :
    (∫ x, traceFn (density p d e) x).re =
      objective p 0 (two d.a d.b d.c) (two e.a e.b e.c) := by
  have hi := (density_band p hd he (show |(0:ℝ)| < 1/2 by norm_num)).trace_int
  have hv : (∫ x, (traceFn (density p d e) x).re) =
      (∫ x, traceFn (density p d e) x).re := integral_re hi
  rw [← hv,objective,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [density_real,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,mul_assoc,Kernel.integrand]


end Sampling

end Subthree.Marginal.Extreme
