import Subthree.HeavySlots

/-! Exponential moments control the probabilities of all completions in any set of at most n labels. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

lemma Family.slot_cost (hf : Family μ u n k C) {b : Fin d → L}
    (hb : frequency μ u b ≤ barrier n d) (i : Fin (d+1))
    {S : Finset L} (hs : S.card ≤ n) :
    speed C * ∑ l ∈ S, frequency μ u (putSlot b i l) ≤
      (d * log n + 5) * barrier n d := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr hf.power
  have he := μ.mean_mono (fun x => sparse_product (hf.product_range b x).1
    (hf.product_range b x).2 (speed C * partialSum u S x) (pow_pos hn d))
  simp only [mul_left_comm (monomial _ _ _) (speed C),Weights.mean_add,
    Weights.mean_scale,log_pow] at he
  have hu : (n ^ d : ℝ)⁻¹ ≤ barrier n d := by
    rw [barrier,← one_div]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (Rates.ell_one _)) (by positivity)
  have hh : (n ^ d : ℝ)⁻¹ * μ.mean (fun x => exp (speed C * partialSum u S x)) ≤
      5 * barrier n d := by
    apply (mul_le_mul_of_nonneg_left (hf.small_exp S hs) (by positivity)).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  have hr := he.trans (add_le_add
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (Nat.cast_nonneg _) (Rates.log_nn _)))
    hh)
  rw [add_mul]
  simp only [partialSum,mul_sum,mean_fin] at hr
  simpa only [frequency,mul_sum,fun l => funext (slot_product u b i l)] using hr

end Subthree.Labels
