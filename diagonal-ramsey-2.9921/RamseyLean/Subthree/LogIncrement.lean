import Subthree.LogSlope

/-! On a scale interval of length h, the log increment over a fraction
r of the interval differs from r times the full increment by at most
u²h². -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def defect (u a r t : ℝ) :=
  (r:ℂ)*logLine u (a+t) - logLine u (a+r*t)

lemma defect_deriv (u a r t : ℝ) :
    HasDerivAt (defect u a r) ((r:ℂ)*(slope u (a+t) - slope u (a+r*t))) t := by
  have ha := (log_deriv u (a+t)).scomp t ((hasDerivAt_id' t).const_add a)
  have hb := (log_deriv u (a+r*t)).scomp t (((hasDerivAt_id' t).const_mul r).const_add a)
  convert (ha.const_mul (r:ℂ)).sub hb using 1
  · rfl
  simp [Complex.real_smul]
  ring

variable {r h : ℝ}

lemma defect_bound (hr : r ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) (u a : ℝ) :
    ‖defect u a r h - defect u a r 0‖ ≤ u^2*h^2 := by
  have hb (t : ℝ) (ht : t ∈ Ico 0 h) :
      ‖(r:ℂ)*(slope u (a+t) - slope u (a+r*t))‖ ≤ u^2*h := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1]
    apply (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans
    apply (slope_bound u (a+t) (a+r*t)).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact abs_le.mpr ⟨by linarith [mul_nonneg hr.1 ht.1,ht.2],
      by linarith [mul_le_of_le_one_left ht.1 hr.2]⟩
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (defect_deriv u a r t).hasDerivWithinAt) hb h (Set.right_mem_Icc.mpr hh)
  rwa [sub_zero,mul_assoc,← sq] at he

def logStep (u a r h : ℝ) := logLine u a - logLine u (a+r*h)

lemma log_error (hr : r ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) (u a : ℝ) :
    ‖logStep u a r h - (r:ℂ)*(logLine u a - logLine u (a+h))‖ ≤ u^2*h^2 := by
  have he : logStep u a r h - (r:ℂ)*(logLine u a - logLine u (a+h)) =
      defect u a r h - defect u a r 0 := by
    simp only [logStep,defect,mul_zero,add_zero]
    ring
  rw [he]
  exact defect_bound hr hh u a


end Inverse

end Subthree.Marginal.Extreme
