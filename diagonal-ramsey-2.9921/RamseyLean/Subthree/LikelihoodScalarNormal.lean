import Subthree.RunCenteredTransfer
import Subthree.NormalSquare

/-! Compute the scalar standard normal moments directly from symmetry and the half-gamma law. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open MeasureTheory ProbabilityTheory Regular
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {n d k : ℕ}

lemma scalar_odd (h : Odd d) : (∫ x : ℝ, x^d ∂gaussianReal 0 1) = 0 := by
  have he := integral_map (μ := gaussianReal 0 1) (φ := fun x : ℝ => -x)
    (by fun_prop) (f := fun x => x^d) (by fun_prop)
  simp only [gaussianReal_map_neg,neg_zero,h.neg_pow,integral_neg] at he
  linarith

lemma scalar_even (k : ℕ) :
    (∫ x : ℝ, x^(2*k) ∂gaussianReal 0 1) = 2^k * (Gamma (1/2+k)/Gamma (1/2)) := by
  have he := integral_map (μ := gaussianReal 0 1) (φ := fun x : ℝ => x^2/2)
    (by fun_prop) (f := fun x => x^k) (by fun_prop)
  simp only [Regular.Normal.half_law,GammaLaw.moment (by norm_num : (0:ℝ) < 1/2),
    div_pow,integral_div,← pow_mul] at he
  rw [he,mul_div_cancel₀ _ (by positivity)]

end Subthree.Frob.Residual.Retain
