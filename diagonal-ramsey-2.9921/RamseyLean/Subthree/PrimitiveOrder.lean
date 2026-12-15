import Subthree.LaplaceOrder

/-! Cumulative integration from zero with a positive weight preserves
the sign order and lifts a descent back to the original function. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Turns


structure Primitive (f g : ℝ → ℝ) where
  weight : ℝ → ℝ
  zero : f 0 = 0
  cont : Continuous f
  pos : ∀ t > 0, 0 < weight t
  deriv : ∀ t > 0, HasDerivAt f (weight t * g t) t

namespace Primitive
variable {f g : ℝ → ℝ} (h : Primitive f g) {x y : ℝ}
include h

lemma slope (hx : 0 ≤ x) (hxy : x < y) :
    ∃ t ∈ Ioo x y, h.weight t * g t = (f y - f x)/(y-x) :=
  exists_hasDerivAt_eq_slope f (fun t => h.weight t * g t) hxy
    h.cont.continuousOn (fun t ht => h.deriv t (hx.trans_lt ht.1))

lemma inc (hx : 0 ≤ x) (hxy : x < y) (he : f x < f y) :
    ∃ t ∈ Ioo x y, 0 < g t := by
  obtain ⟨t,ht,hk⟩ := h.slope hx hxy
  exact ⟨t,ht,pos_of_mul_pos_right ((div_pos (sub_pos.mpr he) (sub_pos.mpr hxy)).trans_eq hk.symm)
    (h.pos t (hx.trans_lt ht.1)).le⟩

lemma dec (hx : 0 ≤ x) (hxy : x < y) (he : f y < f x) :
    ∃ t ∈ Ioo x y, g t < 0 := by
  obtain ⟨t,ht,hk⟩ := h.slope hx hxy
  exact ⟨t,ht,neg_of_mul_neg_right (hk.trans_lt
    (div_neg_of_neg_of_pos (sub_neg.mpr he) (sub_pos.mpr hxy))) (h.pos t (hx.trans_lt ht.1)).le⟩

lemma reflect (hf : Falls f) : Falls g := by
  obtain ⟨u,v,hu,huv,hu₀,hv₀⟩ := hf
  obtain ⟨s,hs,hs'⟩ := h.inc le_rfl hu (h.zero.trans_lt hu₀)
  obtain ⟨t,ht,ht'⟩ := h.dec hu.le huv (hv₀.trans hu₀)
  exact ⟨s,t,hs.1,hs.2.trans ht.1,hs',ht'⟩

lemma order (hg : SignOrder g (Ioi 0)) : SignOrder f (Ioi 0) := by
  intro x y z hx hy _ hxy hyz ha hb hc
  obtain ⟨s,hs,h₁⟩ := h.dec le_rfl hx (ha.trans_eq h.zero.symm)
  obtain ⟨t,ht,h₂⟩ := h.inc (le_of_lt hx) hxy (ha.trans hb)
  obtain ⟨u,hu,h₃⟩ := h.dec (le_of_lt hy) hyz (hc.trans hb)
  exact hg hs.1 (lt_trans hx ht.1) (lt_trans hy hu.1) (hs.2.trans ht.1) (ht.2.trans hu.1) h₁ h₂ h₃

lemma nonzero (hg : ∃ t > 0, g t ≠ 0) : ∃ t > 0, f t ≠ 0 := by
  obtain ⟨t,ht,he⟩ := hg
  by_contra! hz
  have heq : f =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds ht] with x hx
    exact hz x hx
  have hd := ((h.deriv t ht).congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const _ _)
  exact mul_ne_zero (h.pos _ ht).ne' he hd

end Primitive

end Turns

end Subthree.Marginal.Extreme
