import Subthree.GammaBridge

/-! At the rightmost maximum, a nonnegative first difference followed
by a strictly negative one contradicts the comparison of equal steps. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def Step (f : ℝ → ℝ) (x h : ℝ) := f (x+h) - f x

def Comparison (f : ℝ → ℝ) := ∀ h : ℝ, 0 < h →
  ∃ k ∈ Icc (0:ℝ) 1, ∀ x : ℝ, k * Step f x h ≤ Step f (x+h) h

variable {f : ℝ → ℝ}

lemma peak (hc : Continuous f) {x y z : ℝ} (hx : x < y) (hz : y < z)
    (hl : f x < f y) (hr : f z < f y) :
    ∃ t ∈ Ioo x z, ∀ w ∈ Icc x z, f w ≤ f t ∧ (t < w → f w < f t) := by
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (hx.trans hz).le) hc.continuousOn
  obtain ⟨t,ht,hg⟩ := (isCompact_Icc.inter_right (isClosed_eq hc (continuous_const (y := f a)) :
    IsClosed {w | f w = f a})).exists_isGreatest ⟨a,ha,rfl⟩
  have he : f t = f a := ht.2
  have hy : f y ≤ f t := he.symm ▸ hm (show y ∈ Icc x z from ⟨hx.le,hz.le⟩)
  refine ⟨t,⟨lt_of_le_of_ne ht.1.1 (ne_of_apply_ne f (hl.trans_le hy).ne),
    lt_of_le_of_ne ht.1.2 (ne_of_apply_ne f (hr.trans_le hy).ne')⟩,?_⟩
  intro w hw
  have hw' : f w ≤ f t := (hm hw).trans_eq he.symm
  exact ⟨hw',fun h => lt_of_le_of_ne hw' (fun h' => h.not_ge (hg ⟨hw,h'.trans he⟩))⟩

theorem Comparison.order (h : Comparison f) (hc : Continuous f) : Ordered f := by
  rw [ordered_iff]
  intro x y z hx hz ha hb hd
  obtain ⟨t,ht,hm⟩ := peak hc hx hz (ha.trans hb) (hd.trans hb)
  let d := min (t-x) (z-t)
  have h₁ : d ≤ t-x := min_le_left _ _
  have h₂ : d ≤ z-t := min_le_right _ _
  have hp : 0 < d := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  obtain ⟨k,hk,he⟩ := h d hp
  have ha' := (hm (t-d) ⟨by linarith,by linarith [ht.2]⟩).1
  have hb' := (hm (t+d) ⟨by linarith [ht.1],by linarith⟩).2 (by linarith)
  have hu := he (t-d)
  rw [Step,Step,sub_add_cancel] at hu
  exact (sub_neg.mpr hb').not_ge ((mul_nonneg hk.1 (sub_nonneg.mpr ha')).trans hu)


end Inverse

end Subthree.Marginal.Extreme
