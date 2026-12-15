import Subthree.WitnessResponse

/-! Rapid errors still vanish after summing over all blocks or pairs of blocks. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

lemma Rapid.mul_rounds (hf : Rapid f) : Rapid (fun n => (rounds n:ℝ)*f n) := by
  have hab : Rapid (fun n => |(rounds n:ℝ)*f n|) := by
    apply (hf.abs.mul_ell.mul_ell.const 2).smaller
    filter_upwards with n
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have he := mul_le_mul_of_nonneg_right (rounds_range n).2 (abs_nonneg (f n))
    simp only [pow_two,mul_assoc] at he
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _),he⟩
  intro d
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  simpa only [abs_mul,abs_of_pos (pow_pos (ell_pos _) _)] using hab d


end Rates

end Subthree
