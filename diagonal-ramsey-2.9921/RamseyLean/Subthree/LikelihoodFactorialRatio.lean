import Subthree.LikelihoodSinePolynomial

/-! The central binomial coefficient controls the squared Taylor denominator uniformly over all degrees. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}

lemma doubled_factorial (k : ℕ) :
    ((2*k).factorial:ℝ) ≤ 4^k * (k.factorial:ℝ)^2 := by
  have he : (2*k).factorial = k.centralBinom * (k.factorial)^2 := by
    rw [Nat.centralBinom_eq_two_mul_choose,pow_two,← mul_assoc]
    simpa only [show 2*k-k = k by omega] using
      (Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)).symm
  have hh := Nat.mul_le_mul_right (k.factorial^2) (Nat.centralBinom_le_four_pow k)
  rw [he]
  exact_mod_cast hh

lemma ratio_estimate (hr : 0 ≤ r) (hb : 0 < b) (he : 4*r ≤ b) (k : ℕ) :
    (r^k/(k.factorial:ℝ))^2 * ((2*k).factorial / b^(2*k)) ≤ (1/4:ℝ)^k := by
  have hp := pow_le_pow_left₀ hr (show r ≤ b/4 by linarith) k
  calc
    _ ≤ ((b/4)^k/(k.factorial:ℝ))^2 * ((4^k * (k.factorial:ℝ)^2) / b^(2*k)) := by
      gcongr
      exact doubled_factorial k
    _ = _ := by
      rw [div_pow b 4 k,div_pow (1:ℝ),one_pow,pow_mul b,pow_right_comm b 2 k]
      have hf : (0:ℝ) < k.factorial := by positivity
      field_simp

end Chaos

end Subthree.Frob.Residual.Retain
