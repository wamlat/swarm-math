import Subthree.LikelihoodUpper

/-! Two signed exponential estimates give all absolute moments with factorial growth. -/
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

lemma exp_abs_upper (hm : Measurable f₁)
    (h : ∀ t, |t| = r → Upper μ (fun z => exp (t*f₁ z)) M) (hr : 0 ≤ r) :
    Upper μ (fun z => exp (r*|f₁ z|)) (2*M) := by
  rw [two_mul]
  apply ((h r (abs_of_nonneg hr)).add (h (-r) (by rw [abs_neg,abs_of_nonneg hr]))).mono
    (by fun_prop) (fun _ => (exp_pos _).le)
  intro z
  rcases le_total 0 (f₁ z) with hz|hz
  · rw [abs_of_nonneg hz]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos hz,mul_neg,neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

lemma exp_to_power (hm : Measurable f₁) (h : Upper μ (fun z => exp (r*|f₁ z|)) M)
    (hr : 0 < r) (p : ℕ) :
    Upper μ (fun z => |f₁ z|^p) ((p.factorial:ℝ)/r^p * M) := by
  apply (h.scale (by positivity : 0 ≤ (p.factorial:ℝ)/r^p)).mono
    (by fun_prop) (by intro z; positivity)
  intro z
  have ht := Real.pow_div_factorial_le_exp (r*|f₁ z|) (by positivity) p
  rw [mul_pow,div_le_iff₀ (by positivity)] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  simpa only [mul_comm] using ht

end Chaos

end Subthree.Frob.Residual.Retain
