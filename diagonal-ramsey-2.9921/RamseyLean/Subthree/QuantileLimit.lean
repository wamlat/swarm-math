import Subthree.QuantileCompare

/-! Secant slopes turn the uniform comparison into pointwise
convergence of the standardized quantiles. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

namespace GammaData
variable {a x y : ℝ} (q : GammaData a)

lemma decreasing : StrictAntiOn q.curve.v (Ioo (0:ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun t ht => (q.curve.second t ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  have h := interior_subset ht
  rw [(q.curve.second _ h).deriv]
  exact (q.equation t h).1

lemma secant (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (h : x < y) :
    q.curve.v y ≤ _root_.slope q.curve.g x y ∧
    _root_.slope q.curve.g x y ≤ q.curve.v x := by
  have sub : Ioo x y ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hx.1.le hy.2.le
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope q.curve.g q.curve.v h
    (q.curve.cont.mono (Icc_subset_Icc hx.1.le hy.2.le))
    (fun t ht => q.curve.first t (sub ht))
  rw [slope_def_field,← he]
  exact ⟨(q.decreasing (sub ht) hy ht.2).le,(q.decreasing hx (sub ht) ht.1).le⟩

end GammaData

namespace Family
variable (g : Family) (b : Bell)

def row (g : Family) (n : ℕ) := g (n+1) (Nat.succ_pos n)

theorem vanishes : Tendsto (fun n : ℕ => scale (n+1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  simpa only [scale,sqrt_zero] using ((tendsto_const_nhds (x := (2:ℝ))).div_atTop h).sqrt

theorem densities {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => (row g n).curve.g x) atTop (𝓝 (b.ϕ x)) := by
  obtain ⟨K,_,h⟩ := b.uniform
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (show Tendsto (fun n : ℕ => scale (n+1)*K) atTop (𝓝 0) from
      by simpa only [zero_mul] using vanishes.mul_const K)
  rw [Real.dist_eq]
  exact h (row g n) _ hx

theorem slopes {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => _root_.slope (row g n).curve.g x y) atTop
      (𝓝 (_root_.slope b.ϕ x y)) := by
  simp only [slope_def_field]
  exact ((densities g b (Ioo_subset_Icc_self hy)).sub
    (densities g b (Ioo_subset_Icc_self hx))).div_const _

theorem quantiles {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => (row g n).curve.v x) atTop (𝓝 (-b.z x)) := by
  have h := (b.de x hx).tendsto_slope
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro c hc
    obtain ⟨y,hy,hy',he⟩ := (Filter.Eventually.and
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2))
      (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi x))
        ((h.mono_left (nhdsGT_le_nhdsNE x)).eventually (lt_mem_nhds hc)))).exists
    filter_upwards [(slopes g b hx hy).eventually
      (lt_mem_nhds he)] with n hn
    exact hn.trans_le ((row g n).secant hx hy hy').2
  · intro c hc
    obtain ⟨y,hy,hy',he⟩ := (Filter.Eventually.and
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2))
      (Filter.Eventually.and (self_mem_nhdsWithin (s := Iio x))
        ((h.mono_left (nhdsLT_le_nhdsNE x)).eventually (gt_mem_nhds hc)))).exists
    filter_upwards [(slopes g b hx hy).eventually
      (gt_mem_nhds he)] with n hn
    rw [slope_comm] at hn
    exact lt_of_le_of_lt ((row g n).secant hy hx hy').1 hn

end Family
end Subthree.Regular
