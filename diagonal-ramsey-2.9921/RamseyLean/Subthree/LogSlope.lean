import Subthree.FactorLimit

/-! The complex logarithm along each scale ray has a globally
Lipschitz derivative at fixed frequency. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def logLine (u t : ℝ) := Complex.log (linear t u)
def slope (u t : ℝ) := freq u / linear t u

lemma linear_eq (x u : ℝ) : linear x u = 1 + (x:ℂ)*freq u := by
  rw [linear,freq,Complex.ofReal_mul,mul_assoc]

lemma log_deriv (u t : ℝ) : HasDerivAt (logLine u) (slope u t) t := by
  have he : HasDerivAt (fun x => linear x u) (freq u) t := by
    simp only [linear_eq]
    simpa only [one_mul] using ((((hasDerivAt_id' (t:ℂ)).mul_const
      (freq u)).const_add 1).comp_ofReal)
  exact he.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [linear_re]; norm_num)))

lemma slope_diff (u x y : ℝ) :
    slope u x - slope u y =
      freq u ^ 2 * ((y-x:ℝ):ℂ)*simple x u*simple y u := by
  unfold slope simple
  field_simp [linear_ne x u,linear_ne y u]
  simp only [linear_eq,Complex.ofReal_sub]
  ring

lemma slope_bound (u x y : ℝ) : ‖slope u x - slope u y‖ ≤ u^2*|y-x| := by
  have hf : ‖freq u‖^2 = u^2 := by
    rw [freq,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,sq_abs]
  rw [slope_diff,norm_mul,norm_mul,norm_mul,norm_pow,hf,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (by positivity) (simple_bound _ _)).trans
    (mul_le_of_le_one_right (by positivity) (simple_bound _ _))


end Inverse

end Subthree.Marginal.Extreme
