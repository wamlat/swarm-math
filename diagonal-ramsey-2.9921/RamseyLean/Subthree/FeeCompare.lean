import Subthree.FeeSeries

/-! A one-dimensional comparison principle for the gamma quantile
equation. The second derivative sign at the interior maximum is
obtained from the mean value theorem on a right neighbourhood. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set
open scoped Topology

structure Curve where
  g : ℝ → ℝ
  v : ℝ → ℝ
  acc : ℝ → ℝ
  cont : ContinuousOn g (Icc 0 1)
  left : g 0 = 0
  right : g 1 = 0
  first : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (v x) x
  second : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v (acc x) x

namespace Curve

variable {q h : Curve} {x a : ℝ}

lemma peak (hx : x ∈ Ioo (0:ℝ) 1)
    (hm : IsMaxOn (fun t => q.g t - h.g t) (Icc 0 1) x) :
    q.v x = h.v x ∧ q.acc x ≤ h.acc x := by
  have he := sub_eq_zero.mp ((hm.isLocalMax (Icc_mem_nhds hx.1 hx.2)).hasDerivAt_eq_zero
    ((q.first x hx).sub (h.first x hx)))
  refine ⟨he,?_⟩
  by_contra! ha
  have hh := ((q.second x hx).sub (h.second x hx)).tendsto_slope.mono_left
    (nhdsGT_le_nhdsNE x)
  obtain ⟨u,hu,ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hh.eventually
    (lt_mem_nhds (sub_pos.mpr ha)))
  have hb : x < min u 1 := lt_min hu hx.2
  obtain ⟨y,hy,hy'⟩ := exists_between hb
  have hs : Icc x y ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc hx.1.le (le_trans hy'.le (min_le_right _ _))
  obtain ⟨z,⟨hz,hz'⟩,hd⟩ := exists_hasDerivAt_eq_slope _ (fun t => q.v t - h.v t) hy
    ((q.cont.sub h.cont).mono hs) (by
      intro t ht
      have hj : t ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans ht.1,ht.2.trans (lt_of_lt_of_le hy' (min_le_right _ _))⟩
      exact (q.first t hj).sub (h.first t hj))
  have hslope : 0 < _root_.slope (fun t => q.v t - h.v t) x z :=
    ht ⟨hz,hz'.trans (lt_of_lt_of_le hy' (min_le_left _ _))⟩
  rw [slope_def_field] at hslope
  rw [he,sub_self,sub_zero,hd] at hslope
  exact (div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm (hs (right_mem_Icc.mpr hy.le))))
    (sub_nonneg.mpr hy.le)) (sub_nonneg.mpr hz.le)).not_gt hslope

def residual (q : Curve) (a x : ℝ) := q.g x * q.acc x - a * q.v x + 1

theorem compare (hq : ∀ x ∈ Ioo (0:ℝ) 1, q.acc x < 0 ∧ q.residual a x = 0)
    (hh : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ h.g x ∧ h.residual a x ≤ 0)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : q.g p ≤ h.g p := by
  by_contra! bad
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨p,hp⟩ (q.cont.sub h.cont)
  have hv : 0 < q.g y - h.g y := (sub_pos.mpr bad).trans_le (hm hp)
  have hi : y ∈ Ioo (0:ℝ) 1 := by
    refine ⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩
    · rintro rfl
      simp [q.left,h.left] at hv
    · rintro rfl
      simp [q.right,h.right] at hv
  obtain ⟨he,ha⟩ := peak hi hm
  obtain ⟨ha',hr⟩ := hq y hi
  obtain ⟨hg,hr'⟩ := hh y hi
  have he' := (mul_lt_mul_of_neg_right (sub_pos.mp hv) ha').trans_le
    (mul_le_mul_of_nonneg_left ha hg)
  unfold residual at hr hr'
  rw [he] at hr
  linarith only [hr,hr',he']

end Curve
end Subthree.Regular
