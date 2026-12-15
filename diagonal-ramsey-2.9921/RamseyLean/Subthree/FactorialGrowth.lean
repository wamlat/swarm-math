import Subthree.SlotInequality

/-! The series for the exponential gives the required factorial
lower bound with the same power of the order as Stirling's formula. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
namespace Tensor

variable {A B C D I : Type}

lemma factorial_power (s : ℕ) :
    (s:ℝ)^(2*s) ≤ exp 1 ^ s * ((2*s).factorial : ℝ) := by
  rw [Real.exp_one_pow,← div_le_iff₀ (by positivity)]
  exact Real.pow_div_factorial_le_exp _ (by positivity) _

lemma factorial_root {s d : ℕ} {v R : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    (h : ((2*s).factorial : ℝ)^d * v^(2*s) ≤ R^s) :
    (s:ℝ)^(2*d) * v^2 ≤ exp 1 ^ d * R := by
  apply le_of_pow_le_pow_left₀ hs.ne' (by positivity)
  calc
    _ = ((s:ℝ)^(2*s))^d * v^(2*s) := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul, mul_right_comm 2 d s]
    _ ≤ (exp 1 ^ s * ((2*s).factorial : ℝ))^d * v^(2*s) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (factorial_power s) _) (by rw [pow_mul]; positivity)
    _ ≤ (exp 1 ^ d * R)^s := by
      rw [mul_pow,mul_pow, pow_right_comm (exp 1) s d, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)

lemma factorial_zero {d : ℕ} {v b M : ℝ} (hb : b < ↑(2*d : ℕ))
    (hM : 0 ≤ M)
    (h : ∀ᶠ s : ℕ in atTop,
      ((2*s).factorial : ℝ)^d * v^(2*s) ≤ (M * (s:ℝ)^b)^s) : v = 0 := by
  by_contra hn
  have hp : 0 < v^2 := sq_pos_of_ne_zero hn
  have hg := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  obtain ⟨s,hs,ht,hu⟩ :=
    ((eventually_gt_atTop (0:ℕ)).and (h.and (hg.eventually
      (eventually_gt_atTop (exp 1 ^ d * M / v^2))))).exists
  have hl := factorial_root hs (by positivity) ht
  change exp 1 ^ d * M / v^2 < (s:ℝ) ^ ((↑(2*d : ℕ) : ℝ) - b) at hu
  rw [Real.rpow_sub (by positivity), Real.rpow_natCast,
    div_lt_div_iff₀ hp (by positivity),mul_assoc] at hu
  exact hu.not_ge hl

end Tensor
end Subthree.Frob
