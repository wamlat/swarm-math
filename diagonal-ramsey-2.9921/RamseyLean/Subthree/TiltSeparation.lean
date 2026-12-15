import Subthree.TiltSlope

/-! A nonpositive value would give a minimum away from the origin
with a positive left slope. This gives strict separation on (0,∞). -/
noncomputable section
namespace Subthree.Regular.Tilt
open Real MeasureTheory Filter Set
open scoped Topology

variable {n u x : ℝ}

lemma threshold_diff (hp : 0 < P u) (hq : 0 < Q n u) :
    HasDerivAt (threshold n) (-C n u) u := by
  have hi := hasDerivAt_id' u
  have ha : HasDerivAt (A n) (-(n+1)) u := by
    convert ((hi.const_mul (n+1)).const_sub 1) using 1
    · rfl
    · ring
  have hb : HasDerivAt P (1-2*u) u := by
    convert hi.fun_mul (hi.const_sub 1) using 1
    · rfl
    · ring
  have hc : HasDerivAt (Q n) (-2*A n u) u := by
    convert (((hi.const_sub 1).pow 2).fun_add ((hi.pow 2).const_mul n)) using 1
    · rfl
    simp only [A]
    ring
  convert (ha.fun_div (hb.const_mul 2) (by positivity)).fun_add (ha.fun_div hc hq.ne') using 1
  · rfl
  have he : (n+1)*P u + A n u*(1-2*u) = Q n u := by unfold Q P A; ring
  unfold C
  field_simp
  linarith only [congrArg (fun y => y*(Q n u)^2) he]

lemma no_min {g : ℝ → ℝ} (hx : 0 < x) (hz : g 0 = 0)
    (hc : ContinuousOn g (Icc 0 x))
    (hd : ∀ y ∈ Ioc 0 x, g y ≤ 0 → ∃ v : ℝ, 0 < v ∧ HasDerivAt g v y) :
    0 < g x := by
  by_contra! h
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMinOn ⟨x,right_mem_Icc.mpr hx.le⟩ hc
  have he : ∃ z ∈ Ioc 0 x, IsMinOn g (Icc 0 x) z := by
    rcases hy.1.eq_or_lt with h₁|h₁
    · subst y
      exact ⟨x,⟨hx,le_rfl⟩,fun a ha => h.trans (hz.ge.trans (hm ha))⟩
    · exact ⟨y,⟨h₁,hy.2⟩,hm⟩
  obtain ⟨z,hz',hh⟩ := he
  obtain ⟨v,hv,hg⟩ := hd z hz' ((hh (right_mem_Icc.mpr hx.le)).trans h)
  have ht := hg.tendsto_slope.mono_left (nhdsLT_le_nhdsNE z)
  obtain ⟨a,ha,hb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (ht.eventually (lt_mem_nhds hv))
  obtain ⟨w,hw,hw'⟩ := exists_between (max_lt ha hz'.1)
  have hs : 0 < _root_.slope g z w := hb ⟨(le_max_left _ _).trans_lt hw,hw'⟩
  rw [slope_def_field] at hs
  exact (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr
    (hh ⟨(le_max_right _ _).trans hw.le,hw'.le.trans hz'.2⟩))
    (sub_nonpos.mpr hw'.le)).not_gt hs

namespace Law
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : Law ν n)

include h in
lemma continuous_gap :
    ContinuousOn (fun s => s - threshold n (mean ν s)) (Ici 0) := by
  intro s hs
  have hu : 0 < mean ν s := div_pos (M_pos h.support 1 s) (M_pos h.support 0 s)
  have ha : 0 ≤ A n (mean ν s) := by
    rw [h.identity hs]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs) (sub_nonneg.mpr (M_drop h.support s).le))
      (M_pos h.support 0 s).le
  have hn := h.hn
  have ht : mean ν s < 1 := by
    unfold A at ha
    linarith only [ha,mul_le_mul_of_nonneg_right hn hu.le]
  have hp : 0 < P (mean ν s) := mul_pos hu (sub_pos.mpr ht)
  have hq : 0 < Q n (mean ν s) := by unfold Q; positivity
  exact ((hasDerivAt_id' s).fun_sub ((threshold_diff hp hq).comp s
    (h.diff s))).continuousAt.continuousWithinAt

include h in
theorem strict (hx : 0 < x) : threshold n (mean ν x) < x := by
  apply sub_pos.mp
  apply no_min (g := fun s => s - threshold n (mean ν s)) hx _
    (h.continuous_gap.mono Icc_subset_Ici_self)
  · intro s hs hle
    have hu := h.range hs.1
    refine ⟨_,hu.gain hs.1 (sub_nonpos.mp hle),?_⟩
    have hh := (hasDerivAt_id' s).fun_sub
      ((threshold_diff hu.pp hu.qp).comp s (h.equation hs.1))
    rw [neg_mul_neg] at hh
    exact hh
  · simp [threshold,h.initial]

end Law
end Subthree.Regular.Tilt
