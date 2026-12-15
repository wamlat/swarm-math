import Subthree.SamplingTiny

/-! The chosen block size gives an exceptional probability even after any fixed exponential in the number of rounds. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

def blockError (B : ℝ) (n : ℕ) := Sampling.fluctuation (blockSize n) B (eps n)

lemma block_tiny {B : ℝ} (hb : 0 < B) : Tiny (blockError B) := by
  unfold blockError Sampling.fluctuation
  apply Tiny.const
  apply Tiny.of_bound
  intro A
  have hs := (Slow.constant (32*B^2*A)).mul rounds_slow
  have h := (eps_rapid hs (by decide : 0 < 1)).zero
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)] with n ht hn
  refine ⟨(exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
  have he := eps_pos hn
  have hm : 1 ≤ (blockSize n:ℝ)*eps n ^ 5 := by
    rw [← div_le_iff₀ (pow_pos he _),one_div]
    exact (block_range hn).1
  rw [neg_div,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ he
  refine le_trans ?_ (((show (32*B^2*A*rounds n)*eps n ^ 1 ≤ 1 from ht).trans hm).trans_eq
    (show (blockSize n:ℝ)*eps n ^ 5 = blockSize n*eps n ^ 4 * eps n by ring))
  exact le_of_eq (by ring)


end Rates

end Subthree
