import Subthree.FourierRows
import Subthree.TwoRoots

/-! A shape criterion for first variations on the scale interval.
We use the zero count only in its interior. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal


def SignOrder (d : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ ⦃x y z : ℝ⦄, x ∈ s → y ∈ s → z ∈ s → x < y → y < z →
    d x < 0 → 0 < d y → d z < 0 → False

def FewZeros (d : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ ⦃x y z : ℝ⦄, x ∈ s → y ∈ s → z ∈ s → x < y → y < z →
    d x = 0 → d y = 0 → d z = 0 → False

structure Shape (T : ℝ → ℝ) (C : ℝ) where
  d : ℝ → ℝ
  cont : ContinuousOn T (Icc 0 C)
  diff : ∀ x ∈ Ioo 0 C, HasDerivAt T (d x) x
  signs : SignOrder d (Ioo 0 C)
  few : FewZeros d (Ioo 0 C)
  initial : ∀ ⦃x y⦄, x ∈ Ioo 0 C → y ∈ Ioo 0 C → x < y → 0 < d x → d y < 0 → 0 < T 0

namespace Shape
variable {T : ℝ → ℝ} {C x y z w : ℝ} (q : Shape T C)
include q

lemma slope (hx : 0 ≤ x) (hy : y ≤ C) (h : x < y) :
    ∃ u ∈ Ioo x y, u ∈ Ioo 0 C ∧ q.d u = (T y-T x)/(y-x) := by
  have hs : Ioo x y ⊆ Ioo (0:ℝ) C := Ioo_subset_Ioo hx hy
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope T q.d h
    (q.cont.mono (Icc_subset_Icc hx hy)) (fun v hv => q.diff _ (hs hv))
  exact ⟨u,hu,hs hu,he⟩

lemma zero (hx : 0 ≤ x) (hy : y ≤ C) (h : x < y) (e : T x = T y) :
    ∃ u ∈ Ioo x y, u ∈ Ioo 0 C ∧ q.d u = 0 := by
  obtain ⟨u,hu,hs,he⟩ := q.slope hx hy h
  exact ⟨u,hu,hs,by rw [he,e,sub_self,zero_div]⟩

theorem no_four (hx : 0 ≤ x) (hw : w ≤ C) (h : x < y) (k : y < z) (j : z < w)
    (e : T x = T y) (f : T y = T z) (g : T z = T w) : False := by
  obtain ⟨a,ha,ha',ha₀⟩ := q.zero hx ((k.trans j).le.trans hw) h e
  obtain ⟨b,hb,hb',hb₀⟩ := q.zero (hx.trans h.le) (j.le.trans hw) k f
  obtain ⟨c,hc,hc',hc₀⟩ := q.zero (hx.trans (h.trans k).le) hw j g
  exact q.few ha' hb' hc' (ha.2.trans hb.1) (hb.2.trans hc.1) ha₀ hb₀ hc₀

lemma moves (hx : 0 ≤ x) (hy : y ≤ C) (h : x < y) (r : ℝ) :
    ∃ u ∈ Ioo x y, T u ≠ r := by
  by_contra! hb
  obtain ⟨a,ha,ha'⟩ := exists_between h
  obtain ⟨b,hb₁,hb₂⟩ := exists_between ha'
  obtain ⟨c,hc,hc'⟩ := exists_between hb₂
  obtain ⟨d,hd,hd'⟩ := exists_between hc'
  have ea := hb a ⟨ha,ha'⟩
  have eb := hb b ⟨ha.trans hb₁,hb₂⟩
  have ec := hb c ⟨(ha.trans hb₁).trans hc,hc'⟩
  have ed := hb d ⟨((ha.trans hb₁).trans hc).trans hd,hd'⟩
  exact q.no_four (hx.trans ha.le) (hd'.le.trans hy) hb₁ hc hd
    (ea.trans eb.symm) (eb.trans ec.symm) (ec.trans ed.symm)

end Shape

end Subthree.Marginal.Extreme
