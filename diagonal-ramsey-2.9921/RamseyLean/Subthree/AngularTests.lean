import Subthree.SplitWeight

/-! Three identities which average to zero over the angular split. -/
noncomputable section
namespace Subthree.Regular.Tilt
open Real MeasureTheory Filter Set
open scoped Topology

namespace Angular

lemma linear_test (k : ℕ) (c t : ℝ) :
    (∫ b, exp (-(c*t)*b) * (t*b - portion k c t) ∂law k) = 0 := by
  have he (b) : exp (-(c*t)*b) * (t*b - portion k c t) =
      t*term 1 (c*t) b - portion k c t * term 0 (c*t) b := by
    unfold term
    ring
  simp_rw [he]
  rw [integral_sub ((integrable (supported k) 1 _).const_mul _)
      ((integrable (supported k) 0 _).const_mul _),integral_const_mul,integral_const_mul,
    ← M,← M,portion,mean,mul_assoc,div_mul_cancel₀ _ (M_pos (supported _) 0 _).ne',sub_self]

def polynomial (c t b : ℝ) := t*(1-2*b) - 2*c*(t*b)*(t-t*b)

lemma two_test (c t : ℝ) :
    (∫ b, exp (-(c*t)*b) * polynomial c t b ∂law 0) = 0 := by
  have he (b) : exp (-(c*t)*b) * polynomial c t b =
      t*term 0 (c*t) b - (2*t+2*c*t^2)*term 1 (c*t) b + (2*c*t^2)*term 2 (c*t) b := by
    unfold term polynomial
    ring
  have h := ibp 0 (c*t)
  rw [Nat.cast_zero] at h
  have hi (j : ℕ) := integrable (supported 0) j (c*t)
  have hs : Integrable (fun b => t*term 0 (c*t) b - (2*t+2*c*t^2)*term 1 (c*t) b)
      (law 0) := ((hi 0).const_mul _).sub ((hi 1).const_mul _)
  simp_rw [he]
  rw [integral_add hs ((hi 2).const_mul _),
    integral_sub ((hi 0).const_mul _) ((hi 1).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,← M,← M,← M]
  linear_combination -t*h

lemma equal_test (t : ℝ) :
    (∫ b, ((t*b)^2 - 3*(t*b)*(t-t*b)) ∂law 0) = 0 := by
  have h := power_recurrence 0 1
  norm_num at h
  have h₁ : Integrable (fun b => b) (law 0) := by
    have hh := integrable (supported 0) 1 0
    unfold term at hh
    simpa using hh
  have h₂ : Integrable (fun b => b^2) (law 0) := by
    have hh := integrable (supported 0) 2 0
    unfold term at hh
    simpa using hh
  have he (b : ℝ) : (t*b)^2 - 3*(t*b)*(t-t*b) = (4*t^2)*b^2 - (3*t^2)*b := by ring
  simp_rw [he]
  rw [integral_sub (h₂.const_mul _) (h₁.const_mul _),
    integral_const_mul,integral_const_mul]
  linear_combination 2*t^2*h

end Angular
end Subthree.Regular.Tilt
