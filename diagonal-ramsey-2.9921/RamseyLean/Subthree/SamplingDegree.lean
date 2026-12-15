import Subthree.SamplingLength

/-! The number of draws has degree 1/20, leaving slack under the entropy threshold of Section 35. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

lemma Degree.smaller (hg : Degree g a) (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ g n) :
    Degree f a := by
  intro p hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg p hp)
  · exact h.mono fun _ hn => div_nonneg hn.1 (by positivity)
  exact h.mono fun _ hn => div_le_div_of_nonneg_right hn.2 (by positivity)

lemma eps_inv_degree (l : ℕ) :
    Degree (fun n => (eps n ^ l)⁻¹) ((1/100 : ℝ)*l) := by
  have he (n : ℕ) : (eps n ^ l)⁻¹ = (n:ℝ)^((1/100:ℝ)*l) := by
    rw [eps,Real.rpow_neg (Nat.cast_nonneg _),inv_pow,inv_inv,
      Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  simp only [he]
  exact Degree.rpow _

lemma block_degree : Degree (fun n => (blockSize n:ℝ)) (1/20) := by
  have h := (eps_inv_degree 5).scale 2
  norm_num at h
  apply h.smaller
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact ⟨Nat.cast_nonneg _,(block_range hn).2⟩

lemma draws_degree : Degree (fun n => (drawsCount n:ℝ)) (1/20) := by
  simp only [drawsCount,Nat.cast_mul]
  exact block_degree.left rounds_slow

lemma draws_close (C : ℝ) :
    ∀ᶠ n in atTop, (drawsCount n:ℝ)*C ≤ (eps n ^ 6)⁻¹ := by
  have h := ((draws_degree.right (Slow.constant C)).mul (eps_degree 6)).zero (by norm_num)
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)] with n he hn
  rw [← one_div,le_div_iff₀ (pow_pos (eps_pos hn) _)]
  exact he


end Rates

end Subthree
