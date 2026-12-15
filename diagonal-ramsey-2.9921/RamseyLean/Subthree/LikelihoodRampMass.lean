import Subthree.LikelihoodSoftThreshold

/-! The expected selection mass is continuous as the threshold moves, uniformly over the law of the score. -/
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

def rampMass (μ : Measure Ω) (Y : Ω → ℝ) (δ c : ℝ) :=
  ∫ w, ramp δ (c+Y w) ∂μ

lemma ramp_finite (hY : Measurable Y) (δ c : ℝ) :
    Integrable (fun w => ramp δ (c+Y w)) μ := by
  have hm : Measurable (fun w => ramp δ (c+Y w)) := by unfold ramp clipped; fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_nonneg (ramp_mem _ _).1]
  exact (ramp_mem _ _).2

lemma ramp_continuous (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hY : Measurable Y) (hd : 0 < δ) : Continuous (rampMass μ Y δ) := by
  apply Metric.continuous_iff.mpr
  intro x ε he
  refine ⟨ε*δ,mul_pos he hd,?_⟩
  intro y h
  rw [Real.dist_eq] at h ⊢
  have hx := ramp_finite (μ := μ) hY δ x
  have hy := ramp_finite (μ := μ) hY δ y
  rw [rampMass,rampMass,← integral_sub hy hx]
  apply abs_integral_le_integral_abs.trans_lt
  apply lt_of_le_of_lt _ ((div_lt_iff₀ hd).mpr h)
  apply (integral_mono (hy.sub hx).abs (integrable_const (|y-x|/δ)) _).trans_eq
    (HasMean.const _ _).value
  intro w
  simpa only [add_sub_add_right_eq_sub] using! ramp_change hd (y+Y w) (x+Y w)

end Chaos

end Subthree.Frob.Residual.Retain
