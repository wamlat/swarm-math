import Subthree.JointLabels

/-! No set of n joint frequencies in a row can all exceed the
logarithmic threshold. The proof uses an exponential moment directly. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W I J : Type} [Fintype W] {μ : Weights W}
  {n k m : ℕ} {C D : ℝ} {f : W → I → ℝ} {h : W → J → ℝ}

lemma sparse_product {x a : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (y : ℝ) (ha : 0 < a) :
    x*y ≤ log a*x + a⁻¹*exp y := by
  have h : x*(y-log a) ≤ exp (y-log a) := by
    rcases le_total 0 (y-log a) with ht|ht
    · apply (mul_le_of_le_one_left ht hx').trans
      linarith only [Real.add_one_le_exp (y-log a)]
    exact (mul_nonpos_of_nonneg_of_nonpos hx ht).trans (exp_pos _).le
  rw [exp_sub,exp_log ha,div_eq_inv_mul] at h
  linarith only [h]

lemma smallSums.exponential (hh : smallSums μ h n D) (hn : ∀ i q, 0 ≤ h i q) (hd : 0 < D)
    {T : Finset J} (ht : T.card ≤ n) :
    μ.mean (fun i => exp (speed D*partialSum h T i)) ≤ 5 := by
  have he := exp_power (μ := μ) (ps_nn hn T) (le_refl (1:ℝ)) hd (by
    intro p hp
    rw [one_mul]
    exact hh T ht p hp)
  norm_num at he
  exact he

def shortCost (n : ℕ) (C D : ℝ) := (C*log n + 5) / speed D

variable [Fintype I] [Fintype J]

theorem Family.row_cost (hf : Family μ f n k C) (hh : Family μ h n m D)
    (l : I) {T : Finset J} (ht : T.card ≤ n) :
    ∑ q ∈ T, joint μ n f h l q ≤ shortCost n C D := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hf.power
  have hp := zero_lt_one.trans_le hn
  have he := μ.mean_mono (fun i => sparse_product (hf.nonneg i l) (hf.one i l)
    (speed D*partialSum h T i) hp)
  simp only [mul_left_comm (f _ l) (speed D),Weights.mean_add,Weights.mean_scale] at he
  have hb := he.trans (add_le_add (mul_le_mul_of_nonneg_left (hf.rare l) (log_nonneg hn))
    (mul_le_mul_of_nonneg_left (hh.tails.exponential hh.nonneg hh.constant ht)
      (inv_pos.mpr hp).le))
  rw [joint_sums,shortCost,le_div_iff₀ (speed_pos hh.constant)]
  have he' := mul_le_mul_of_nonneg_left hb hp.le
  rw [mul_add,← mul_assoc (n:ℝ) (n:ℝ)⁻¹,mul_inv_cancel₀ hp.ne',one_mul,
    mul_left_comm (n:ℝ) (log _),mul_div_cancel₀ _ hp.ne'] at he'
  linarith only [he']

def high (r : J → ℝ) (δ : ℝ) : Finset J := univ.filter (fun q => δ ≤ r q)

theorem Family.degree (hf : Family μ f n k C) (hh : Family μ h n m D) (l : I)
    {δ : ℝ} (hd : shortCost n C D < n*δ) :
    (high (joint μ n f h l) δ).card < n := by
  by_contra! hbad
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hbad
  have hl : ∑ _q ∈ T, δ ≤ ∑ q ∈ T, joint μ n f h l q :=
    sum_le_sum fun _ hq => (mem_filter.mp (ht hq)).2
  rw [sum_const,nsmul_eq_mul,he] at hl
  exact hd.not_ge (hl.trans (hf.row_cost hh l he.le))

end Labels
end Subthree
