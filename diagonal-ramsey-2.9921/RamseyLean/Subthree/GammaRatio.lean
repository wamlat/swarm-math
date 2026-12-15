import Subthree.GammaLaw

/-! Bounds for the ratio of the lower gamma integral to its flux.
Each recursion raises the shape by one. The terminal ratio lies
between zero and two once the shape reaches twice the argument. -/
namespace Subthree.Regular.GammaLaw
open Real Set
noncomputable section

variable {s x : ℝ}

lemma cdf_step (hs : 0 < s) (hx : 0 < x) :
    cdf s x = flux s x + cdf (s+1) x := by
  let f := fun y => cdf s y - flux s y - cdf (s+1) y
  have ht : 0 < s+1 := by positivity
  have hc : ContinuousOn f (Icc 0 x) :=
    (((cont hs).sub (flux_cont hs).continuousOn).sub (cont ht)).mono Icc_subset_Ici_self
  have hd (y : ℝ) (hy : y ∈ Ioo 0 x) : HasDerivAt f 0 y := by
    have hp := hy.1
    have hg := Gamma_pos_of_pos hs
    convert ((derivative hs hp).sub (flux_derivative hs hp)).sub (derivative ht hp) using 1
    rw [weight,weight,Gamma_add_one hs.ne',add_sub_cancel_right,rpow_sub_one hp.ne']
    field_simp
    ring
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope f hx hc
    (fun u hu => (hd _ hu).differentiableAt.differentiableWithinAt)
  rw [(hd _ hy).deriv,sub_zero] at he
  have h := (div_eq_zero_iff.mp he.symm).resolve_right hx.ne'
  simp only [f,zero,flux_zero hs,sub_zero] at h
  linarith only [h]

lemma flux_step (hs : 0 < s) (hx : 0 < x) :
    flux (s+1) x = flux s x * (x/(s+1)) := by
  rw [flux,flux,Gamma_add_one hs.ne',rpow_add_one hx.ne']
  have := Gamma_pos_of_pos hs
  field_simp

lemma cdf_top (hs : 0 < s) (hx : 0 < x) (h : 2*x ≤ s) :
    cdf s x ≤ 2*flux s x := by
  let f := fun y => 2*flux s y - cdf s y
  have hc : ContinuousOn f (Icc 0 x) :=
    (((flux_cont hs).continuousOn.const_mul _).sub (cont hs)).mono Icc_subset_Ici_self
  have hd (y : ℝ) (hy : y ∈ Ioo 0 x) :
      HasDerivAt f ((1-2*y/s)*(weight s y/Gamma s)) y := by
    convert ((flux_derivative hs hy.1).const_mul 2).sub (derivative hs hy.1) using 1
    ring
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope f hx hc
    (fun u hu => (hd _ hu).differentiableAt.differentiableWithinAt)
  have hu : 0 ≤ deriv f y := by
    rw [(hd _ hy).deriv]
    refine mul_nonneg (sub_nonneg.mpr ((div_le_one hs).mpr (by linarith [hy.2]))) ?_
    exact div_nonneg (mul_pos (exp_pos _) (rpow_pos_of_pos hy.1 _)).le (Gamma_pos_of_pos hs).le
  rw [he,sub_zero,le_div_iff₀ hx,zero_mul] at hu
  simpa only [f,zero,flux_zero hs,mul_zero,sub_zero,sub_nonneg] using hu

def ratio (s x : ℝ) := cdf s x / flux s x

lemma ratio_step (hs : 0 < s) (hx : 0 < x) :
    ratio s x = 1 + x/(s+1)*ratio (s+1) x := by
  rw [ratio,ratio,cdf_step hs hx,flux_step hs hx]
  have := flux_pos hs hx
  field_simp

lemma ratio_bounds (hs : 0 < s) (hx : 0 < x) (h : 2*x ≤ s) :
    ratio s x ∈ Icc (0:ℝ) 2 := by
  have hp := flux_pos hs hx
  exact ⟨div_nonneg ((distribution hs).mass hx).1.le hp.le,
    (div_le_iff₀ hp).mpr (cdf_top hs hx h)⟩

end
end Subthree.Regular.GammaLaw
