import Subthree.WitnessMassAbsolute

/-! A sufficiently high exponential tail in the short length absorbs the row and column product bounds and the entry size. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

def rowTail (w : ℝ) (n : ℕ) := 3 * exp (-((2*w+2)*rounds n))

lemma nat_le_exp {n : ℕ} (hn : 0 < n) : (n:ℝ) ≤ exp (rounds n:ℝ) := by
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr hn)).mp
  exact (le_add_of_nonneg_left zero_le_one).trans (ell_rounds n)

lemma row_tail_decay (w : ℝ) :
    Rapid (fun n => (n:ℝ)*(exp (w*rounds n)^2 * rowTail w n)) := by
  apply (Slow.constant 3).div_nat.smaller
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold rowTail
  refine ⟨by positivity,?_⟩
  have he : exp (w*rounds n)^2 * (3*exp (-((2*w+2)*rounds n))) =
      3 / (exp (rounds n:ℝ))^2 := by
    rw [mul_left_comm,← Real.exp_nat_mul,← Real.exp_add,div_eq_mul_inv,
      ← Real.exp_nat_mul,← Real.exp_neg]
    push_cast
    congr 2
    ring
  rw [he,le_div_iff₀ (by positivity)]
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg n) (nat_le_exp hn) 2
  field_simp
  linarith only [hh]


end Rates

end Subthree
