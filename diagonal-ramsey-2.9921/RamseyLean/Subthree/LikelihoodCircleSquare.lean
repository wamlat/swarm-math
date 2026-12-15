import Subthree.LikelihoodCauchyBound

/-! Jensen's inequality for the square of the mean modulus on a circle. -/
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

abbrev arcMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 (2*π))

lemma arc_const (c : ℝ) : (∫ _ : ℝ, c ∂arcMeasure) = (2*π)*c := by
  rw [integral_const,smul_eq_mul,arcMeasure,Measure.real,Measure.restrict_apply_univ,
    ← Measure.real,Real.volume_real_Ioc,sub_zero,max_eq_left Real.two_pi_pos.le]

lemma arc_square (hf : Continuous f₁) :
    ((2*π)⁻¹ * ∫ θ, f₁ θ ∂arcMeasure)^2 ≤
      (2*π)⁻¹ * ∫ θ, (f₁ θ)^2 ∂arcMeasure := by
  let c := (2*π)⁻¹ * ∫ θ, f₁ θ ∂arcMeasure
  have hi : Integrable f₁ arcMeasure := hf.integrableOn_Ioc
  have hj : Integrable (fun θ => (f₁ θ)^2) arcMeasure := (hf.pow 2).integrableOn_Ioc
  have ht := integral_mono (hi.const_mul (2*c)) (hj.add (integrable_const (c^2)))
    (fun θ => show 2*c*f₁ θ ≤ (f₁ θ)^2 + c^2 by nlinarith [sq_nonneg (f₁ θ-c)])
  simp only [Pi.add_apply,integral_add hj (integrable_const _),integral_const_mul,arc_const] at ht
  have hc : (∫ θ, f₁ θ ∂arcMeasure) = (2*π)*c := (mul_inv_cancel_left₀ Real.two_pi_pos.ne' _).symm
  change c^2 ≤ _
  rw [← div_eq_inv_mul,le_div_iff₀ Real.two_pi_pos]
  rw [hc] at ht
  linarith only [ht]

end Chaos

end Subthree.Frob.Residual.Retain
