import Subthree.WitnessNetGain

/-! An unnormalized entropy test for a restricted set of rows, allowing zero retained mass. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Growth
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t n : ℝ}

open Frob.Residual Frob.Residual.Pivot Rates

lemma entropy_point {w q z g : ℝ} (hw : 0 ≤ w) (hg : 0 ≤ g)
    (p : Prop) (he : p → w ≠ 0 → exp z ≤ g) :
    w * (Sampling.hit p * z) ≤ Ent.xlog w + 1 +
      w * Sampling.hit p * q + g * exp (-q) := by
  have hn := mul_nonneg hg (exp_pos (-q)).le
  by_cases hp : p
  · rw [Sampling.hit_one hp,one_mul,mul_one]
    rcases hw.eq_or_lt with h|h
    · rw [← h,Ent.xlog_zero,zero_mul,zero_mul]
      linarith only [hn]
    have hx := mul_le_mul_of_nonneg_right (he hp h.ne') (exp_pos (-q)).le
    rw [← exp_add,← sub_eq_add_neg] at hx
    linarith only [Ent.xlog_line hw (z-q),hx,hw]
  have ht := Ent.xlog_line hw 0
  rw [exp_zero,zero_mul] at ht
  simp only [Sampling.hit_zero hp,zero_mul,mul_zero]
  linarith only [ht,hw,hn]

lemma changed_cost {g : W → ℝ} {q r : ℝ}
    (hd : Ent.Density σ μ h) (hg : ∀ u, 0 ≤ g u) (hr : 1/2 ≤ r)
    (hc : r * μ.mean g ≤ exp q) :
    σ.mean g * exp (-(q+h)) ≤ 2 := by
  have he : σ.mean g ≤ exp h * μ.mean g := by
    simp only [Weights.mean,mul_sum]
    exact sum_le_sum fun u _ => (mul_le_mul_of_nonneg_right (hd.bound u) (hg u)).trans_eq
      (by ring)
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),exp_add]
  apply he.trans
  have ht := (mul_le_mul_of_nonneg_right hr (μ.mean_nonneg hg)).trans hc
  linarith only [mul_le_mul_of_nonneg_left ht (exp_pos h).le]

lemma entropy_budget {g z : W → ℝ} {q r : ℝ} {p : W → Prop}
    (hd : Ent.Density σ μ h) (hf : ∀ u, 0 ≤ f u) (hg : ∀ u, 0 ≤ g u) (hr : 1/2 ≤ r)
    (hc : r * μ.mean g ≤ exp q) (he : ∀ u, p u → f u ≠ 0 → exp (z u) ≤ g u) :
    σ.mean (fun u => f u * (Sampling.hit (p u) * z u)) ≤
      σ.mean (fun u => Ent.xlog (f u)) + 3 +
        σ.mean (fun u => f u * Sampling.hit (p u)) * (q+h) := by
  have ht := σ.mean_mono fun u => entropy_point (q := q+h) (hf u) (hg u) (p u) (he u)
  rw [Weights.mean_add,Weights.mean_add,Weights.mean_add,Weights.mean_const,
    Weights.mean_right,Weights.mean_right] at ht
  linarith only [ht,changed_cost hd hg hr hc]


end Growth

end Subthree
