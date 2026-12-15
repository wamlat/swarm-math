import Subthree.Angular
import Subthree.TiltSeparation

/-! A single integration by parts gives the required tilted identity
for every positive multiplicity. -/
noncomputable section
namespace Subthree.Regular.Tilt
open Real MeasureTheory Filter Set
open scoped Topology

namespace Angular

def primitive (k : ℕ) (s x : ℝ) :=
  sin x * cos x^(k+1) * exp (-s*B x)

def output (k : ℕ) (s x : ℝ) :=
  U k 0 s x - ((k:ℝ)+1+1)*U k 1 s x - 2*s*(U k 1 s x - U k 2 s x)

set_option maxHeartbeats 600000 in
lemma diff (k : ℕ) (s x : ℝ) :
    HasDerivAt (primitive k s) (output k s x) x := by
  have hd := (hasDerivAt_sin x).fun_mul ((hasDerivAt_cos x).pow (k+1))
  have he := (((hasDerivAt_sin x).pow 2).const_mul (-s)).exp
  convert hd.fun_mul he using 1
  · rfl
  simp only [output,U,term,B,Pi.pow_apply,Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel,pow_zero,pow_one,pow_succ (cos x) k]
  have hid := sin_sq_add_cos_sq x
  linear_combination (cos x^k * exp (-s*sin x^2) * (2*s*sin x^2-1)) * hid

lemma ibp (k : ℕ) (s : ℝ) :
    2*s*(M (law k) 1 s - M (law k) 2 s) =
      M (law k) 0 s - ((k:ℝ)+1+1)*M (law k) 1 s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := π/2)
    (fun x _ => diff k s x) (by
      apply Continuous.intervalIntegrable
      unfold output U term B
      fun_prop)
  have hi (j : ℕ) : IntervalIntegrable (U k j s) volume 0 (π/2) := by
    apply Continuous.intervalIntegrable
    unfold U term B
    fun_prop
  unfold output at h
  rw [intervalIntegral.integral_sub ((hi 0).sub ((hi 1).const_mul _))
      ((hi 1 |>.sub (hi 2)).const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi 1) (hi 2),
    intervalIntegral.integral_sub (hi 0) ((hi 1).const_mul _),
    intervalIntegral.integral_const_mul] at h
  simp only [primitive,cos_pi_div_two,sin_zero,zero_pow (Nat.succ_ne_zero _),
    mul_zero,zero_mul,sub_zero] at h
  simp only [moment]
  linear_combination -((raw k univ)⁻¹).toReal * h

theorem beta (k : ℕ) : Law (law k) ((k:ℝ)+1) :=
  ⟨le_add_of_nonneg_left (Nat.cast_nonneg _),supported k,fun s _ => ibp k s⟩

theorem strict (k : ℕ) {s : ℝ} (hs : 0 < s) :
    threshold ((k:ℝ)+1) (mean (law k) s) < s := (beta k).strict hs

end Angular
end Subthree.Regular.Tilt
