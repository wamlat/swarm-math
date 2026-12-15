import Subthree.AngleIdentity

/-! Integer moments of the angular fraction. -/
noncomputable section
namespace Subthree.Regular.Tilt
open Real MeasureTheory Filter Set
open scoped Topology

namespace Angular

def antideriv (k j : ℕ) (x : ℝ) := sin x^(2*j+1)*cos x^(k+1)

def increment (k j : ℕ) (x : ℝ) :=
  (2*(j:ℝ)+1)*U k j 0 x - (2*j+(k:ℝ)+2)*U k (j+1) 0 x

lemma power_deriv (k j : ℕ) (x : ℝ) :
    HasDerivAt (antideriv k j) (increment k j x) x := by
  have h := ((hasDerivAt_sin x).pow (2*j+1)).fun_mul ((hasDerivAt_cos x).pow (k+1))
  convert h using 1
  · rfl
  simp only [Pi.pow_apply]
  simp only [increment,U,term,B,neg_zero,zero_mul,exp_zero,mul_one,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    pow_succ,pow_mul]
  linear_combination -((2*(j:ℝ)+1)*cos x^k*(sin x^2)^j) * sin_sq_add_cos_sq x

lemma power_recurrence (k j : ℕ) :
    ((j:ℝ) + ((k:ℝ)+2)/2) * (∫ b, b^(j+1) ∂law k) =
      ((j:ℝ)+1/2) * (∫ b, b^j ∂law k) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π/2)
    (fun x _ => power_deriv k j x) (by
      apply Continuous.intervalIntegrable
      unfold increment U term B
      fun_prop)
  have hi (l : ℕ) : IntervalIntegrable (U k l 0) volume 0 (π/2) := by
    apply Continuous.intervalIntegrable
    unfold U term B
    fun_prop
  unfold increment at h
  rw [intervalIntegral.integral_sub ((hi _).const_mul _) ((hi _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  simp only [antideriv,cos_pi_div_two,sin_zero,zero_pow (Nat.succ_ne_zero _),
    mul_zero,zero_mul,sub_zero] at h
  have hh (r : ℕ) : (∫ b, b^r ∂law k) = M (law k) r 0 := by simp [M,term]
  rw [hh,hh,moment,moment]
  linear_combination -(((raw k univ)⁻¹).toReal/2) * h

end Angular
end Subthree.Regular.Tilt
