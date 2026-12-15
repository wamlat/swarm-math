import Subthree.LikelihoodTaylorEnergy

/-! The geometric bound on the squared approximation error tends to zero for every fixed interior radius. -/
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

theorem tail_zero (hr : 0 ≤ r) (ht : r < 1) (M : ℝ) :
    Tendsto (fun n => (tailRate r n)^2*M) atTop (𝓝 0) := by
  have h := (((tendsto_pow_atTop_nhds_zero_of_lt_one hr ht).mul_const r).mul_const
    (1-r)⁻¹).pow 2
  simpa only [tailRate,pow_succ,zero_mul,zero_pow (by decide : 2 ≠ 0)] using h.mul_const M

end Chaos

end Subthree.Frob.Residual.Retain
