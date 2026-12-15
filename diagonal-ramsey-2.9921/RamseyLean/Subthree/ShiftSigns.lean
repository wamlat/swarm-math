import Subthree.ShiftCurve

/-! The sign conditions on the first variation follow from a sign
condition on a translated function of just one real variable. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Turns


namespace Curve
variable (p : Curve)

structure Behavior : Prop where
  vanish : Tendsto p.e atBot (𝓝 0)
  left : ∃ t < 0, p.j t ≠ 0
  nonzero : ∃ t > 0, p.j t ≠ 0
  order : SignOrder p.j Set.univ

theorem initial (h : p.Behavior) (hk : Falls p.kernel) : 0 < p.e 0 := by
  obtain ⟨u,v,hu,hv,he,hk⟩ := p.kernel_fall hk
  have hm : MonotoneOn p.e (Iic 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _) p.ce.continuousOn
      (fun w _ => (p.third w).differentiableAt.differentiableWithinAt)
    rw [interior_Iic]
    intro w hw
    rw [(p.third w).deriv]
    exact le_of_not_gt fun hn =>
      h.order (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (lt_trans hw hu) hv hn he hk
  by_contra! h₀
  obtain ⟨t,ht,hj⟩ := h.left
  have heq : p.e =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds ht] with w hw
    have hl : 0 ≤ p.e w := by
      apply le_of_tendsto h.vanish
      filter_upwards [eventually_le_atBot w] with z hz
      exact hm (hz.trans (le_of_lt hw)) (le_of_lt hw) hz
    exact le_antisymm ((hm (le_of_lt hw) (show (0:ℝ) ≤ 0 from le_rfl) (le_of_lt hw)).trans h₀) hl
  exact hj (((p.third t).congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const _ _))

def rate (x : ℝ) := -(x⁻¹)
def result (x : ℝ) := (x^3)⁻¹ * L p.kernel (rate x)

lemma mono_rate {x y : ℝ} (hx : 0 < x) (hxy : x < y) : rate x < rate y :=
  neg_lt_neg (by simpa only [one_div] using one_div_lt_one_div_of_lt hx hxy)

lemma below_rate {x C b : ℝ} (hx : x ∈ Ioo (0:ℝ) C) (hc : C ≤ 1) (hb : -1 < b) :
    rate x < b := by
  have he := mono_rate hx.1 (hx.2.trans_le hc)
  exact he.trans (by simpa [rate] using hb)

theorem shape {C b : ℝ} {T : ℝ → ℝ} (hc : C ≤ 1) (hb : -1 < b) (hp : p.Behavior)
    (hg : Good p.kernel b) (ht : ContinuousOn T (Icc 0 C))
    (hd : ∀ x ∈ Ioo (0:ℝ) C, HasDerivAt T (p.result x) x)
    (h₀ : T 0 = p.e 0 / 2) : Nonempty (Shape T C) := by
  refine ⟨⟨p.result,ht,hd,?_,?_,?_⟩⟩
  · intro x y z hx hy hz hxy hyz ha he hf
    exact hg.order (below_rate hx hc hb) (below_rate hy hc hb) (below_rate hz hc hb)
      (mono_rate hx.1 hxy) (mono_rate hy.1 hyz)
      (neg_of_mul_neg_right ha (inv_nonneg.mpr (pow_nonneg hx.1.le _)))
      (pos_of_mul_pos_right he (inv_nonneg.mpr (pow_nonneg hy.1.le _)))
      (neg_of_mul_neg_right hf (inv_nonneg.mpr (pow_nonneg hz.1.le _)))
  · intro x y z hx hy hz hxy hyz ha he hf
    exact hg.zeros (below_rate hx hc hb) (below_rate hy hc hb) (below_rate hz hc hb)
      (mono_rate hx.1 hxy) (mono_rate hy.1 hyz)
      ((mul_eq_zero.mp ha).resolve_left (inv_pos.mpr (pow_pos hx.1 _)).ne')
      ((mul_eq_zero.mp he).resolve_left (inv_pos.mpr (pow_pos hy.1 _)).ne')
      ((mul_eq_zero.mp hf).resolve_left (inv_pos.mpr (pow_pos hz.1 _)).ne')
  intro x y hx hy hxy ha he
  rw [h₀]
  exact half_pos (p.initial hp (hg.descent (mono_rate hx.1 hxy) (below_rate hy hc hb)
    (pos_of_mul_pos_right ha (inv_nonneg.mpr (pow_nonneg hx.1.le _)))
    (neg_of_mul_neg_right he (inv_nonneg.mpr (pow_nonneg hy.1.le _)))))

end Curve

end Turns

end Subthree.Marginal.Extreme
