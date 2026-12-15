import Subthree.RunQuadraticAssociation

/-! The exponential moment of the square of a standard normal, up to the pole. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {X Y : Ω → ℝ} {J : Type} {H : J → Ω → ℝ}
variable {a t d : ℝ}

lemma square_mgf (ha : a < 1) :
    (∫ x, exp (a*(x^2/2)) ∂gaussianReal 0 1) = exp (-log (1-a)/2) := by
  have hp := sub_pos.mpr ha
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he (x : ℝ) : gaussianPDFReal 0 1 x • exp (a*(x^2/2)) =
      (√(2*π))⁻¹ * exp (-((1-a)/2)*x^2) := by
    simp only [smul_eq_mul,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,
      mul_assoc,← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_gaussian,inv_mul_eq_div,← sqrt_div (by positivity)]
  have hr : π / ((1-a)/2) / (2*π) = (1-a)⁻¹ := by
    have := Real.pi_pos
    field_simp
  rw [hr,Real.sqrt_inv,neg_div,Real.exp_neg,← Real.log_sqrt hp.le,
    Real.exp_log (Real.sqrt_pos.mpr hp)]

lemma mgf_scaled_square (hd : 0 ≤ d) (ht : 2*d*t < 1) :
    (∫ x, exp (t*((√d*x)^2-d)) ∂gaussianReal 0 1) = exp (Marginal.atom (2*d) t) := by
  have he (x : ℝ) : exp (t*((√d*x)^2-d)) =
      exp (-t*d) * exp ((2*d*t)*(x^2/2)) := by
    rw [← Real.exp_add,mul_pow,sq_sqrt hd]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul,square_mgf ht,← Real.exp_add,Marginal.atom]
  congr 1
  ring

end Subthree.Frob.Loeb
