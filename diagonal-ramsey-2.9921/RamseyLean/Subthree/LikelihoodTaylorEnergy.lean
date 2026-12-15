import Subthree.LikelihoodCircleFubini

/-! A uniform bound on the Gaussian second moment on a circle gives geometric mean square approximation by Taylor polynomials. -/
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
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Y : Ω → ℂ → ℂ} {f₁ : ℝ → ℝ}

theorem taylor_energy {D : Ω → ℝ}
    (hr : 0 < r₀) (hz : ‖z‖ < r₀)
    (hf : ∀ w, DifferentiableOn ℂ (Y w) (Metric.closedBall 0 r₀))
    (hc : ∀ w, Continuous (fun θ => ‖Y w (circleMap 0 r₀ θ)‖))
    (hm : Measurable (fun p : Ω × ℝ => ‖Y p.1 (circleMap 0 r₀ p.2)‖^2))
    (hb : ∀ θ, Upper μ (fun w => ‖Y w (circleMap 0 r₀ θ)‖^2) M)
    (hd : Measurable D) (hn : ∀ w, 0 ≤ D w)
    (he : ∀ w, D w = ‖Y w z - partialTaylor (Y w) z n‖^2) :
    Upper μ D ((tailRate (‖z‖ / r₀) n)^2*M) := by
  have hi := arc_fubini (g := fun w θ => ‖Y w (circleMap 0 r₀ θ)‖^2) hm
    (fun _ _ => sq_nonneg _) hb
  apply (hi.scale (sq_nonneg _)).mono hd hn
  intro w
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (taylor_tail hr (hf w) hz n) 2).trans
  rw [mul_pow,mul_comm,circleMean,intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact mul_le_mul_of_nonneg_left (arc_square (hc w)) (sq_nonneg _)

end Chaos

end Subthree.Frob.Residual.Retain
