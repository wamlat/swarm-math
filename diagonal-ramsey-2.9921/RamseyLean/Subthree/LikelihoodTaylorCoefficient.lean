import Subthree.LikelihoodSquaredUniform

/-! Convert the Cauchy integral coefficients on a closed disk to ordinary complex Taylor coefficients at the origin. -/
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
open scoped NNReal ENNReal
variable {F : ℂ → ℂ} {z : ℂ} {R : ℝ} {r₀ : ℝ≥0}

def taylor (F : ℂ → ℂ) (n : ℕ) := iteratedDeriv n F 0 / (n.factorial : ℂ)

def partialTaylor (F : ℂ → ℂ) (z : ℂ) (n : ℕ) :=
  ∑ k ∈ range (n+1), z^k * taylor F k

lemma cauchy_taylor (hr : 0 < r₀) (hf : DifferentiableOn ℂ F (Metric.closedBall 0 r₀))
    (z : ℂ) (n : ℕ) :
    (cauchyPowerSeries F 0 r₀ n) (fun _ => z) = z^n * taylor F n := by
  have ha := hf.hasFPowerSeriesOnBall hr
  have he := ha.hasFPowerSeriesAt.eq_formalMultilinearSeries ha.analyticAt.hasFPowerSeriesAt
  rw [he,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm]
  rfl

lemma cauchy_sum (hr : 0 < r₀) (hf : DifferentiableOn ℂ F (Metric.closedBall 0 r₀))
    (hz : ‖z‖ < r₀) : HasSum (fun n => z^n * taylor F n) (F z) := by
  have h : z ∈ Metric.eball (0:ℂ) (r₀:ℝ≥0∞) := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_coe_iff (norm_nonneg _)]
    exact hz
  simpa only [zero_add,cauchy_taylor hr hf] using (hf.hasFPowerSeriesOnBall hr).hasSum h

end Chaos

end Subthree.Frob.Residual.Retain
