import Subthree.RunDeletionProof

/-! Recover the strict numerical inequality for the least forcing number from the graph formulation. -/
noncomputable section
namespace Subthree
open Overlaps Filter Real

lemma Conclusion.bound (h : Conclusion) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (ramseyNumber k k : ℝ) < (2.9921 : ℝ)^k := by
  obtain ⟨N,hN⟩ := h.2.2
  refine ⟨N,fun k hk => ?_⟩
  obtain ⟨r,hr,hb,_⟩ := hN k hk
  exact lt_of_le_of_lt (Nat.cast_le.mpr (ramsey_le (k := k) (l := k) hr.1)) hb

lemma scaled_iff (k r : ℕ) :
    (r : ℝ) < (2.9921 : ℝ)^k ↔ r * 10000^k < 29921^k := by
  rw [show (2.9921 : ℝ) = 29921 / 10000 by norm_num,div_pow,lt_div_iff₀ (by positivity)]
  norm_cast

end Subthree
