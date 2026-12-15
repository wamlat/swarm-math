import Subthree.GroupSums

/-! A shifted binomial expansion that will give both point probabilities and exponential moments. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}

def shift (r : ℕ) (t : ℝ) (k : ℕ) := t ^ k / (k.factorial:ℝ) / (r.factorial:ℝ)

lemma shift_term (r n : ℕ) (t : ℝ) (k : ℕ) :
    shift r t k * (n.descFactorial (r+k):ℝ) =
      (t ^ k * ((n-r).choose k:ℝ)) * (n.choose r:ℝ) := by
  have he := Nat.descFactorial_mul_descFactorial (k := r) (m := r+k) (n := n)
    (Nat.le_add_right r k)
  rw [Nat.add_sub_cancel_left] at he
  rw [shift,← he,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem shift_sum (r n : ℕ) (t : ℝ) :
    HasSum (fun k => shift r t k * (n.descFactorial (r+k):ℝ))
      ((t+1)^(n-r) * (n.choose r:ℝ)) := by
  simp_rw [shift_term]
  apply HasSum.mul_right
  have he := add_pow t 1 (n-r)
  simp only [one_pow,mul_one] at he
  rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  rw [mem_range] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

end Subthree.Poisson
