import Subthree.VariationShape

/-! Elementary closure properties of the sign order. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate


def Ordered (f : ℝ → ℝ) := SignOrder f Set.univ
variable {f g : ℝ → ℝ}

lemma ordered_iff : Ordered f ↔
    ∀ ⦃x y z : ℝ⦄, x < y → y < z → f x < 0 → 0 < f y → f z < 0 → False :=
  ⟨fun h _ _ _ => h (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _),
    fun h _ _ _ _ _ _ hx => h hx⟩

lemma Ordered.limit {u : ℕ → ℝ → ℝ} (h : ∀ i, Ordered (u i))
    (he : ∀ t, Tendsto (fun i => u i t) atTop (𝓝 (f t))) : Ordered f := by
  rw [ordered_iff]
  intro x y z hx hy h₁ h₂ h₃
  obtain ⟨i,ha,hb,hc⟩ := ((he x).eventually (gt_mem_nhds h₁) |>.and
    (((he y).eventually (lt_mem_nhds h₂)).and ((he z).eventually (gt_mem_nhds h₃)))).exists
  exact ordered_iff.mp (h i) hx hy ha hb hc

lemma Ordered.copy (h : Ordered g) {m k : ℝ → ℝ} (hm : ∀ t, 0 < m t)
    (hk : StrictMono k) (he : ∀ t, f t = m t * g (k t)) : Ordered f := by
  rw [ordered_iff]
  intro x y z hx hy h₁ h₂ h₃
  rw [he] at h₁ h₂ h₃
  exact ordered_iff.mp h (hk hx) (hk hy) (neg_of_mul_neg_right h₁ (hm _).le)
    (pos_of_mul_pos_right h₂ (hm _).le) (neg_of_mul_neg_right h₃ (hm _).le)

lemma Ordered.reflect (h : Ordered f) : Ordered (fun t => f (-t)) := by
  rw [ordered_iff]
  intro x y z hx hy h₁ h₂ h₃
  exact ordered_iff.mp h (neg_lt_neg hy) (neg_lt_neg hx) h₃ h₂ h₁

lemma increase {x y : ℝ} (h : ∀ t, HasDerivAt f (g t) t) (hxy : x < y) (he : f x < f y) :
    ∃ u ∈ Ioo x y, 0 < g u := by
  obtain ⟨u,hu,hg⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun _ ht => (h _).continuousAt.continuousWithinAt) (fun _ _ => h _)
  exact ⟨u,hu,(div_pos (sub_pos.mpr he) (sub_pos.mpr hxy)).trans_eq hg.symm⟩

lemma decrease {x y : ℝ} (h : ∀ t, HasDerivAt f (g t) t) (hxy : x < y) (he : f y < f x) :
    ∃ u ∈ Ioo x y, g u < 0 := by
  obtain ⟨u,hu,hg⟩ := exists_hasDerivAt_eq_slope f g hxy
    (fun _ ht => (h _).continuousAt.continuousWithinAt) (fun _ _ => h _)
  exact ⟨u,hu,hg.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr he) (sub_pos.mpr hxy))⟩

theorem Ordered.left (h : Ordered g) (d : ∀ t, HasDerivAt f (g t) t)
    (h₀ : Tendsto f atBot (𝓝 0)) : Ordered f := by
  rw [ordered_iff]
  intro x y z hx hy h₁ h₂ h₃
  obtain ⟨w,hw,he⟩ := ((eventually_lt_atBot x).and (h₀.eventually (lt_mem_nhds h₁))).exists
  obtain ⟨a,ha,h₄⟩ := decrease d hw he
  obtain ⟨b,hb,h₅⟩ := increase d hx (h₁.trans h₂)
  obtain ⟨c,hc,h₆⟩ := decrease d hy (h₃.trans h₂)
  exact ordered_iff.mp h (ha.2.trans hb.1) (hb.2.trans hc.1) h₄ h₅ h₆

theorem Ordered.right (h : Ordered g) (d : ∀ t, HasDerivAt f (-(g t)) t)
    (h₀ : Tendsto f atTop (𝓝 0)) : Ordered f := by
  rw [ordered_iff]
  intro x y z hx hy h₁ h₂ h₃
  obtain ⟨w,hw,he⟩ := ((eventually_gt_atTop z).and (h₀.eventually (lt_mem_nhds h₃))).exists
  obtain ⟨a,ha,h₄⟩ := increase (g := fun t => -g t) d hx (h₁.trans h₂)
  obtain ⟨b,hb,h₅⟩ := decrease (g := fun t => -g t) d hy (h₃.trans h₂)
  obtain ⟨c,hc,h₆⟩ := increase (g := fun t => -g t) d hw he
  exact ordered_iff.mp h (ha.2.trans hb.1) (hb.2.trans hc.1)
    (neg_pos.mp h₄) (neg_neg_iff_pos.mp h₅) (neg_pos.mp h₆)

end Inverse

end Subthree.Marginal.Extreme
