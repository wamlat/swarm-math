import Subthree.CliqueMissingTotal

/-! Separate rows with few misses from those charged to the total number of misses. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace ES
variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Colour V} {W Q S Y Z : Finset V} {μ : Weights V}
  {N k : ℕ} {j : Bool} {p a b c d t δ ε : ℝ}

def lossScale (p d : ℝ) (N : ℕ) := exp (-(N:ℝ) * (16*d*log p))

lemma pattern_majorant (hn : 0 < N) (hp : 0 < p) (hu : p < 1) (hd : 0 < d) (k : ℕ) :
    (1:ℝ) ≤ lossScale p d N * patternWeight p k + (k:ℝ) / (N*(8*d)) := by
  have hv : 0 < (N:ℝ)*(8*d) := by positivity
  by_cases h : (k:ℝ) ≤ N*(8*d)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [lossScale,patternWeight,← exp_add,Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonpos_right h (log_nonpos hp.le hu.le)]
  exact le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (exp_pos _).le)
    ((one_le_div hv).mpr (le_of_not_ge h))

lemma pattern_weighted (C : Colour V) (W Q : Finset V) (μ : Weights V)
    (hn : 0 < N) (hp : 0 < p) (hu : p < 1) (hd : 0 < d)
    (ha : ∀ x, μ.mass x ≤ a) :
    mass μ W ≤ a * lossScale p d N * (∑ x ∈ W, patternWeight p (misses C Q x).card) +
      (∑ x ∈ W, μ.mass x * ((misses C Q x).card:ℝ)) / (N*(8*d)) := by
  rw [mul_sum,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h := mul_le_mul_of_nonneg_left
    (pattern_majorant hn hp hu hd (misses C Q x).card) (μ.nonneg x)
  rw [mul_one,mul_add,← mul_div_assoc,← mul_assoc] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ha x) (exp_pos _).le) (exp_pos _).le) _)

end ES

end Subthree
