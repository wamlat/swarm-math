import Subthree.GammaCurve

/-! Invert an increasing distribution function on the half line.
The quantile is set to zero outside the open probability interval.
Only compositions with functions vanishing at both ends are extended. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

structure PositiveCDF where
  P : ℝ → ℝ
  zero : P 0 = 0
  cont : ContinuousOn P (Ici 0)
  strict : StrictMonoOn P (Ici 0)
  top : Tendsto P atTop (𝓝 1)

namespace PositiveCDF
variable (u : PositiveCDF)

lemma mass {x : ℝ} (hx : 0 < x) : u.P x ∈ Ioo (0:ℝ) 1 := by
  have hl := u.strict (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  rw [u.zero] at hl
  have hb : u.P (x+1) ≤ 1 := by
    apply ge_of_tendsto u.top
    filter_upwards [eventually_ge_atTop (x+1)] with y hy
    exact u.strict.monotoneOn (by simp; linarith) (by simp; linarith) hy
  exact ⟨hl,(u.strict (mem_Ici.mpr hx.le) (by simp; linarith) (by linarith)).trans_le hb⟩

lemma exists_point (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : ∃ x : ℝ, 0 < x ∧ u.P x = p := by
  obtain ⟨b,hb,hp'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (u.top.eventually (lt_mem_nhds hp.2))).exists
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo hb.le (u.cont.mono Icc_subset_Ici_self)
    (show p ∈ Ioo (u.P 0) (u.P b) from ⟨by rw [u.zero]; exact hp.1,hp'⟩)
  exact ⟨x,hx.1,he⟩

def y (p : ℝ) :=
  if h : p ∈ Ioo (0:ℝ) 1 then (u.exists_point p h).choose else 0

lemma inv {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : 0 < u.y p ∧ u.P (u.y p) = p := by
  simp only [y,hp,↓reduceDIte]
  exact (u.exists_point p hp).choose_spec

lemma lt {x p : ℝ} (hx : 0 < x) (hp : p ∈ Ioo (0:ℝ) 1) :
    u.y p < x ↔ p < u.P x := by
  rw [← u.strict.lt_iff_lt (mem_Ici.mpr (u.inv hp).1.le) (mem_Ici.mpr hx.le),
    (u.inv hp).2]

lemma gt {x p : ℝ} (hx : 0 < x) (hp : p ∈ Ioo (0:ℝ) 1) :
    x < u.y p ↔ u.P x < p := by
  rw [← u.strict.lt_iff_lt (mem_Ici.mpr hx.le) (mem_Ici.mpr (u.inv hp).1.le),
    (u.inv hp).2]

lemma continuous {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : ContinuousAt u.y p := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    rcases le_or_gt x 0 with h|h
    · filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
      exact h.trans_lt (u.inv hq).1
    · filter_upwards [Ioo_mem_nhds hp.1 hp.2,lt_mem_nhds ((u.gt h hp).mp hx)] with q hq he
      exact (u.gt h hq).mpr he
  · intro x hx
    have h := (u.inv hp).1.trans hx
    filter_upwards [Ioo_mem_nhds hp.1 hp.2,gt_mem_nhds ((u.lt h hp).mp hx)] with q hq he
    exact (u.lt h hq).mpr he

lemma lower : Tendsto u.y (𝓝[>] 0) (𝓝[>] 0) := by
  have he : ∀ᶠ p in 𝓝[>] (0:ℝ), p ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with p h₀ h₁
    exact ⟨h₀,h₁⟩
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,he.mono (fun p hp => (u.inv hp).1)⟩
  · intro x hx
    exact he.mono fun p hp => hx.trans (u.inv hp).1
  · intro x hx
    filter_upwards [he,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (u.mass hx).1)] with p hp ht
    exact (u.lt hx hp).mpr ht

lemma upper : Tendsto u.y (𝓝[<] 1) atTop := by
  apply tendsto_atTop.mpr
  intro x
  let z := max x 1
  have hz : 0 < z := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds zero_lt_one),mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (u.mass hz).2)]
      with p h₁ h₀ ht
  exact (le_max_left _ _).trans ((u.gt hz ⟨h₀,h₁⟩).mpr ht).le

theorem extend {Q : ℝ → ℝ} (hz : Q 0 = 0) (hl : Tendsto Q (𝓝[>] 0) (𝓝 0))
    (hr : Tendsto Q atTop (𝓝 0)) (hc : ∀ x : ℝ, 0 < x → ContinuousAt Q x) :
    ContinuousOn (fun p => Q (u.y p)) (Icc (0:ℝ) 1) := by
  intro p hp
  rcases hp.1.eq_or_lt with he|he
  · subst p
    apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici]
    unfold ContinuousWithinAt
    dsimp only
    rw [show Q (u.y 0) = 0 by simp [y,hz]]
    exact hl.comp u.lower
  rcases hp.2.eq_or_lt with he'|he'
  · subst p
    apply ContinuousWithinAt.mono _ Icc_subset_Iic_self
    rw [← continuousWithinAt_Iio_iff_Iic]
    unfold ContinuousWithinAt
    dsimp only
    rw [show Q (u.y 1) = 0 by simp [y,hz]]
    exact hr.comp u.upper
  exact ((hc _ (u.inv ⟨he,he'⟩).1).comp (u.continuous ⟨he,he'⟩)).continuousWithinAt

end PositiveCDF
end Subthree.Regular
