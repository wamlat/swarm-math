import Subthree.RunThresholdLimit

/-! Allow any power of the number of groups when passing from the squared error at matches to an absolute error at the leaders. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}

lemma weighted_distance {I : Type} (s t : Finset I) (hs : s ⊆ t)
    (u : I → ℝ) (d : ℕ) (a : ℝ) :
    a * ((s.card:ℝ)^d * ∑ l ∈ s, |u l|) ≤
      a^2 * (t.card:ℝ)^(2*d+1) + ∑ l ∈ t, (u l)^2 := by
  rw [← mul_assoc,mul_sum]
  have he (l : I) : a*(s.card:ℝ)^d*|u l| ≤ (a*(s.card:ℝ)^d)^2 + (u l)^2 := by
    nlinarith only [sq_nonneg (a*(s.card:ℝ)^d-|u l|),sq_abs (u l),
      sq_nonneg (a*(s.card:ℝ)^d),sq_nonneg (u l)]
  apply (sum_le_sum (s := s) (fun l _ => he l)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_pow,← pow_mul]
  apply add_le_add _ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
  rw [Nat.mul_comm d 2,mul_left_comm,← pow_succ']
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hs)) _) (sq_nonneg _)

end Subthree.Frob.Prefix
