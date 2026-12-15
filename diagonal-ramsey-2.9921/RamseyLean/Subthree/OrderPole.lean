import Subthree.OrderInverse

/-! Multiplication by the transform of an exponential on either half-line. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate


def pole (a u : ℝ) : ℂ := (a:ℂ) / (a + (u:ℂ)*Complex.I)
def attach (a : ℝ) (A : ℝ → ℂ) (u : ℝ) := A u * pole a u

variable {a : ℝ} {A : ℝ → ℂ}

lemma pole_ne (ha : a ≠ 0) (u : ℝ) : (a:ℂ) + (u:ℂ)*Complex.I ≠ 0 := by
  intro e
  exact ha (by simpa using congrArg Complex.re e)

lemma pole_norm (ha : a ≠ 0) (u : ℝ) : ‖pole a u‖ ≤ 1 := by
  rw [pole,norm_div,div_le_one (norm_pos_iff.mpr (pole_ne ha u)),Complex.norm_real,Real.norm_eq_abs]
  simpa using Complex.abs_re_le_norm ((a:ℂ)+(u:ℂ)*Complex.I)

lemma attach_bound (ha : a ≠ 0) (A : ℝ → ℂ) (u : ℝ) :
    ‖attach a A u‖ ≤ ‖A u‖ := by
  rw [attach,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (pole_norm ha _)

lemma attach_int (ha : a ≠ 0) (hi : Integrable A) : Integrable (attach a A) := by
  have hc : Continuous (pole a) := Continuous.div continuous_const (by fun_prop) (pole_ne ha)
  exact hi.norm.mono' (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Eventually.of_forall (attach_bound ha _))

lemma pole_identity (ha : a ≠ 0) (u : ℝ) :
    pole a u * ((u:ℂ)*Complex.I) = a*(1 - pole a u) := by
  have hh : pole a u * ((a:ℂ)+(u:ℂ)*Complex.I) = a := div_mul_cancel₀ _ (pole_ne ha _)
  linear_combination hh

lemma pole_deriv (ha : a ≠ 0) (A : ℝ → ℂ) (x u : ℝ) :
    HasDerivAt (fun t => integrand (attach a A) t u)
      (a*(integrand A x u - integrand (attach a A) x u)) x := by
  have he := ((((hasDerivAt_id' (x:ℂ)).const_mul (u:ℂ)).mul_const Complex.I).cexp.const_mul
    (attach a A u)).real_of_complex
  have hh : attach a A u * (Complex.exp ((u:ℂ)*x*Complex.I) *
      ((u:ℂ)*1*Complex.I)) =
        a * (A u * oscillation x u - attach a A u * oscillation x u) := by
    rw [oscillation,Complex.ofReal_mul,attach,mul_one]
    linear_combination (A u * Complex.exp ((u:ℂ)*x*Complex.I)) * pole_identity ha u
  rw [hh,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re] at he
  simpa only [integrand,oscillation,Complex.ofReal_mul] using he

end Inverse

end Subthree.Marginal.Extreme
