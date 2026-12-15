import Subthree.Secant

/-! Taylor estimates for the complex exponential on a line segment,
using the larger endpoint modulus. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

def path (z w : ℂ) (t : ℝ) := Complex.exp (z + (t:ℂ)*(w-z))
def primitive (z w : ℂ) (t : ℝ) := (1+(1-(t:ℂ))*(w-z))*path z w t

lemma path_deriv (z w : ℂ) (t : ℝ) :
    HasDerivAt (path z w) (path z w t * (w-z)) t := by
  simpa only [path,one_mul] using!
    (((hasDerivAt_id' (t:ℂ)).mul_const (w-z)).const_add z).cexp.comp_ofReal

lemma primitive_deriv (z w : ℂ) (t : ℝ) :
    HasDerivAt (primitive z w) ((1-(t:ℂ))*(path z w t*(w-z)^2)) t := by
  have he := ((((hasDerivAt_id' (t:ℂ)).const_sub 1).mul_const (w-z)).const_add 1).comp_ofReal
  convert he.mul (path_deriv z w t) using 1
  · rfl
  ring

variable {z w : ℂ} {M : ℝ}

lemma path_bound (hz : exp z.re ≤ M) (hw : exp w.re ≤ M) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖path z w t‖ ≤ M := by
  rw [path,Complex.norm_exp,show z+(t:ℂ)*(w-z) = chord t z w from by
    rw [← chord_sub]; ring]
  exact chord_exp ht hz hw

lemma exp_lip (hz : exp z.re ≤ M) (hw : exp w.re ≤ M) :
    ‖Complex.exp w - Complex.exp z‖ ≤ M*‖w-z‖ := by
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (path_deriv z w t).hasDerivWithinAt)
    (C := M*‖w-z‖) (fun t ht => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (path_bound hz hw (Ico_subset_Icc_self ht)) (norm_nonneg _))
  simpa [path] using he

lemma exp_second (hz : exp z.re ≤ M) (hw : exp w.re ≤ M) :
    ‖Complex.exp w - (1+(w-z))*Complex.exp z‖ ≤ M*‖w-z‖^2/2 := by
  let F := fun t : ℝ => (1-(t:ℂ))*(path z w t*(w-z)^2)
  have hc : Continuous F := by unfold F path; fun_prop
  have he : (∫ t in (0:ℝ)..1, F t) = Complex.exp w - (1+(w-z))*Complex.exp z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => primitive_deriv z w t) (hc.intervalIntegrable _ _)]
    simp [primitive,path]
  rw [← he]
  apply (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (g := fun t : ℝ => (1-t)*(M*‖w-z‖^2)) _ (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq
  · rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub
      intervalIntegrable_const ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),integral_id,
      intervalIntegral.integral_const,smul_eq_mul]
    ring
  apply Eventually.of_forall
  intro t ht
  unfold F
  rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2),norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (path_bound hz hw (Ioc_subset_Icc_self ht)) (sq_nonneg _)) (sub_nonneg.mpr ht.2)


end Cells

end Sampling

end Subthree.Marginal.Extreme
