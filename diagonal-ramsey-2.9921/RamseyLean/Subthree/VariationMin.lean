import Subthree.VariationShape

/-! There is at most one positive minimizer. Ties with zero force
a positive minimum value. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal


namespace Shape
variable {T : ℝ → ℝ} {C x y z : ℝ} (q : Shape T C)
include q

lemma before (hx : 0 < x) (hu : x ≤ C) (hm : IsMinOn T (Icc 0 C) x) :
    ∃ u ∈ Ioo 0 C, u < x ∧ q.d u < 0 := by
  obtain ⟨v,hv,he⟩ := q.moves le_rfl hu hx (T x)
  have hg : T x < T v := lt_of_le_of_ne (hm ⟨hv.1.le,hv.2.le.trans hu⟩) he.symm
  obtain ⟨u,ha,hb,hs⟩ := q.slope hv.1.le hu hv.2
  exact ⟨u,hb,ha.2,hs.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr hg) (sub_pos.mpr hv.2))⟩

lemma between (hx : 0 ≤ x) (hy : y ≤ C) (h : x < y)
    (hm : IsMinOn T (Icc 0 C) x) (he : T y = T x) :
    ∃ u ∈ Ioo 0 C, ∃ v ∈ Ioo 0 C, x < u ∧ u < v ∧ 0 < q.d u ∧ q.d v < 0 := by
  obtain ⟨w,hw,ha⟩ := q.moves hx hy h (T x)
  have hl := hx.trans hw.1.le
  have hr := hw.2.le.trans hy
  have hg : T x < T w := lt_of_le_of_ne (hm ⟨hl,hr⟩) ha.symm
  obtain ⟨u,hu,hu',h₁⟩ := q.slope hx hr hw.1
  obtain ⟨v,hv,hv',h₂⟩ := q.slope hl hy hw.2
  rw [he] at h₂
  exact ⟨u,hu',v,hv',hu.1,hu.2.trans hv.1,
    (div_pos (sub_pos.mpr hg) (sub_pos.mpr hw.1)).trans_eq h₁.symm,
    h₂.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr hg) (sub_pos.mpr hw.2))⟩

theorem unique (hx : 0 < x) (hu : x ≤ C) (hy : 0 < y) (hv : y ≤ C)
    (hm : IsMinOn T (Icc 0 C) x) (hn : IsMinOn T (Icc 0 C) y) : x = y := by
  wlog h : x ≤ y generalizing x y
  · exact (this hy hv hx hu hn hm (le_of_not_ge h)).symm
  rcases h.eq_or_lt with e|e
  · exact e
  have he : T y = T x := le_antisymm (hn ⟨hx.le,hu⟩) (hm ⟨hy.le,hv⟩)
  obtain ⟨u,hu',v,hv',h₁,h₂,h₃,h₄⟩ := q.between hx.le hv e hm he
  obtain ⟨w,hw,h₅,h₆⟩ := q.before hx hu hm
  exact (q.signs hw hu' hv' (h₅.trans h₁) h₂ h₆ h₃ h₄).elim

theorem tied (hy : 0 < y) (hv : y ≤ C) (hm : IsMinOn T (Icc 0 C) 0)
    (hn : IsMinOn T (Icc 0 C) y) : 0 < T 0 := by
  have he : T y = T 0 := le_antisymm (hn ⟨le_rfl,hy.le.trans hv⟩) (hm ⟨hy.le,hv⟩)
  obtain ⟨u,hu,v,hv',_,h₂,h₃,h₄⟩ := q.between le_rfl hv hy hm he
  exact q.initial hu hv' h₂ h₃ h₄

end Shape

end Subthree.Marginal.Extreme
