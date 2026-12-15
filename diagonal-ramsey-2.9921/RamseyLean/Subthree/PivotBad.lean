import Subthree.PivotPayment

/-! A pointwise inequality for the exceptional pivots, paid for by two squared errors and a second exponential moment. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

lemma good (hc : 0 < c) {m z y : ℝ} (hm : 0 ≤ m)
    (h1 : |m-1| ≤ 1) (h2 : |m*z-y| ≤ 1) :
    exp ((c/4)*y) ≤ exp (c/4) * (1 + exp ((c/2)*z)) := by
  have hy : y ≤ 1 + m*z := by linarith only [(abs_le.mp h2).1]
  rw [mul_add,mul_one,← Real.exp_add]
  rcases le_total 0 z with hz|hz
  · apply (le_add_of_nonneg_left (exp_pos _).le).trans' _
    rw [Real.exp_le_exp]
    have h : m ≤ 2 := by linarith only [(abs_le.mp h1).2]
    have he := hy.trans (add_le_add_right (mul_le_mul_of_nonneg_right h hz) 1)
    linarith only [mul_le_mul_of_nonneg_left he hc.le]
  apply (le_add_of_nonneg_right (exp_pos _).le).trans' _
  rw [Real.exp_le_exp]
  exact mul_le_of_le_one_right (by positivity) (by
    linarith only [hy,mul_nonpos_of_nonneg_of_nonpos hm hz])

lemma bad (hc : 0 < c) {m z y H : ℝ} (hm : 0 ≤ m) (hH : 0 < H) :
    exp ((c/4)*y) ≤ exp (c/4) * (1 + exp ((c/2)*z)) +
      exp ((c/4)*y)^2 / H + H * ((m-1)^2 + (m*z-y)^2) := by
  by_cases hb : 1 ≤ (m-1)^2 + (m*z-y)^2
  · have he (x : ℝ) : x ≤ x^2/H + H := by
      rw [← sub_le_iff_le_add,le_div_iff₀ hH]
      linarith only [sq_nonneg (x-H),sq_nonneg x,sq_nonneg H]
    exact (he _).trans (add_le_add (le_add_of_nonneg_left (by positivity))
      (le_mul_of_one_le_right hH.le hb))
  have hl (v w : ℝ) (hv : ¬ 1 ≤ v^2+w^2) : |v| ≤ 1 := by
    by_contra! h
    have : 1^2 < |v|^2 := pow_lt_pow_left₀ h zero_le_one (by decide)
    rw [sq_abs] at this
    exact hv (by linarith only [this,sq_nonneg w])
  apply (good hc hm (hl _ _ hb) (hl _ _ (by rwa [add_comm]))).trans
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end Pivot
end Subthree.Weighted

