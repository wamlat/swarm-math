import Subthree.LikelihoodTaylorCoefficient

/-! The mean modulus on a circle controls the full geometric Taylor tail inside it. -/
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

def circleMean (F : ℂ → ℂ) (R : ℝ) :=
  (2*π)⁻¹ * ∫ θ : ℝ in 0..2*π, ‖F (circleMap 0 R θ)‖

lemma taylor_bound (hr : 0 < r₀) (hf : DifferentiableOn ℂ F (Metric.closedBall 0 r₀))
    (z : ℂ) (n : ℕ) :
    ‖z^n * taylor F n‖ ≤ circleMean F r₀ * (‖z‖ / r₀)^n := by
  rw [← cauchy_taylor hr hf]
  apply ((cauchyPowerSeries F 0 r₀ n).le_opNorm (fun _ => z)).trans
  apply (mul_le_mul_of_nonneg_right (norm_cauchyPowerSeries_le _ _ _ _) (by positivity)).trans
  rw [abs_of_nonneg r₀.coe_nonneg,Fin.prod_const,circleMean,div_eq_mul_inv,mul_pow]
  exact le_of_eq (by ring)

def tailRate (q : ℝ) (n : ℕ) := q^(n+1) * (1-q)⁻¹

theorem taylor_tail (hr : 0 < r₀) (hf : DifferentiableOn ℂ F (Metric.closedBall 0 r₀))
    (hz : ‖z‖ < r₀) (n : ℕ) :
    ‖F z - partialTaylor F z n‖ ≤ circleMean F r₀ * tailRate (‖z‖ / r₀) n := by
  let q := ‖z‖ / r₀
  have hq : q < 1 := (div_lt_one (by positivity)).mpr hz
  have ha := hasSum_geometric_of_lt_one (div_nonneg (norm_nonneg _) r₀.coe_nonneg) hq
  have hh := (hasSum_nat_add_iff' (n+1)).mpr (cauchy_sum hr hf hz)
  apply hh.norm_le_of_bounded ((ha.mul_left (q^(n+1))).mul_left (circleMean F r₀))
  intro k
  exact (taylor_bound hr hf z _).trans_eq (by rw [Nat.add_comm k,pow_add])

end Chaos

end Subthree.Frob.Residual.Retain
