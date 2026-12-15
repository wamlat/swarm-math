import Subthree.LikelihoodRampMass

/-! The second moment controls the expected missing mass at either end of a bounded interval of shifts. -/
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
variable [IsProbabilityMeasure μ] {ε δ C d' : ℝ} {Y : Ω → ℝ}

lemma ramp_low (hd : 0 < δ) (hC : 0 < C) (x : ℝ) :
    C * ramp δ (-C+x) ≤ 1 + x^2 := by
  rcases le_total x C with h|h
  · rw [ramp_zero hd (by linarith),mul_zero]
    positivity
  apply (mul_le_of_le_one_right hC.le (ramp_mem _ _).2).trans
  nlinarith [sq_nonneg (x-1)]

lemma ramp_high (hd : 0 < δ) (hC : 0 < C) (x : ℝ) :
    C * (1-ramp δ (C+x)) ≤ 1+δ + x^2 := by
  rcases le_total δ (C+x) with h|h
  · rw [ramp_one hd h,sub_self,mul_zero]
    positivity
  apply (mul_le_of_le_one_right hC.le (sub_le_self _ (ramp_mem _ _).1)).trans
  nlinarith [sq_nonneg (x+1)]

lemma ramp_bracket (hY : Measurable Y) (h : Upper μ (fun w => (Y w)^2) M)
    (hd : 0 < δ) (hC : 0 < C) (ha : 1+M ≤ C*d) (hb : 1+δ+M ≤ C*(1-d)) :
    d ∈ Set.Icc (rampMass μ Y δ (-C)) (rampMass μ Y δ C) := by
  have hx := ramp_finite (μ := μ) hY δ (-C)
  have hy := ramp_finite (μ := μ) hY δ C
  have hu := integral_mono (hx.const_mul C) ((integrable_const 1).add h.1)
    (fun w => ramp_low hd hC (Y w))
  have hv := integral_mono (((integrable_const 1).sub hy).const_mul C)
    ((integrable_const (1+δ)).add h.1) (fun w => ramp_high hd hC (Y w))
  simp only [Pi.add_apply,Pi.sub_apply,integral_const_mul,integral_add (integrable_const _) h.1,
    integral_sub (integrable_const _) hy,integral_const,probReal_univ,one_smul] at hu hv
  unfold rampMass
  constructor <;> apply (mul_le_mul_iff_right₀ hC).mp <;> linarith only [hu,hv,ha,hb,h.2]

end Chaos

end Subthree.Frob.Residual.Retain
