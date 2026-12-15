import Subthree.LikelihoodMomentRate

/-! Uniform exponential estimates for weighted coordinates and centered squares under a product Gaussian law. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
open Ent (HasMean)
open Ent.Normal (turn turn_law turn_meas stretch slide surplus gain)
variable {I J K Ω : Type} [Fintype I] [Fintype J] [Fintype K] [MeasurableSpace Ω]
  {μ : Measure Ω} {x r d : ℝ} {a : I → ℝ}
variable {f₁ f₂ : Ω → ℝ} {M N : ℝ}
variable {v : I → ℝ} {b : Vec I} {T : Matrix I I ℝ}

lemma diagonal_exp (hL : 0 ≤ L) (h : ∑ i, (a i)^2 ≤ L^2) :
    Upper (stdLaw I) (fun w => exp (rate L * |centeredSquares a w|)) (2*envelope L) := by
  apply exp_abs_upper (by unfold centeredSquares; fun_prop) _ (rate_pos hL).le
  intro r hr
  have hh (i : I) := entry_le hL h i
  apply Upper.of_mean (squares_transform a r (fun i => (rate_le hL hr (hh i)).trans_lt
    (by norm_num)))
  apply Real.exp_le_exp.mpr
  have hb := sum_le_sum (s := univ) fun i _ => square_log_bound hL hr (hh i)
  rw [← mul_sum] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8*(rate L)^2)]

lemma linear_exp (hL : 0 ≤ L) (h : ∑ i, (a i)^2 ≤ L^2) :
    Upper (stdLaw I) (fun w => exp (rate L * |∑ i, a i*w i|)) (2*envelope L) := by
  apply exp_abs_upper (by fun_prop) _ (rate_pos hL).le
  intro r hr
  have he := Frame.exp_integral (fun i => r*a i)
  simp only [mul_assoc,← mul_sum,mul_pow] at he
  refine ⟨Integrable.of_integral_ne_zero (he.trans_ne (exp_pos _).ne'),he.trans_le ?_⟩
  apply Real.exp_le_exp.mpr
  rw [← hr,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg r),
    mul_nonneg (sq_nonneg r) (sq_nonneg L)]

end Chaos

end Subthree.Frob.Residual.Retain
