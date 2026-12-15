import Subthree.LikelihoodCircleSquare

/-! Integrate squared moduli first in the Gaussian sample and then in the angle. A common slice bound gives product integrability. -/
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

lemma arc_fubini {g : Ω → ℝ → ℝ} (hg : Measurable (Function.uncurry g))
    (hn : ∀ w θ, 0 ≤ g w θ)
    (hb : ∀ θ, Upper μ (fun w => g w θ) M) :
    Upper μ (fun w => (2*π)⁻¹ * ∫ θ, g w θ ∂arcMeasure) M := by
  have hh : Integrable (Function.uncurry g) (μ.prod arcMeasure) := by
    apply (integrable_prod_iff' hg.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun θ => (hb θ).1),?_⟩
    refine Integrable.of_bound ?_ M ?_
    · exact hg.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    filter_upwards with θ
    simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (hn _ θ)]
    rw [abs_of_nonneg (integral_nonneg (fun w => hn w θ))]
    exact (hb θ).2
  refine ⟨hh.integral_prod_left.const_mul _,?_⟩
  rw [integral_const_mul,integral_integral_swap hh,← div_eq_inv_mul,div_le_iff₀ Real.two_pi_pos,
    mul_comm M,← arc_const]
  exact integral_mono hh.integral_prod_right (integrable_const _) (fun θ => (hb θ).2)

end Chaos

end Subthree.Frob.Residual.Retain
