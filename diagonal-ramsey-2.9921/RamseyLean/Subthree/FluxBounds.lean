import Subthree.GammaFactor
import Subthree.PriceExp

/-! Weighted comparisons with the gamma flux. No flux value needs
to be stored in a certificate. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

noncomputable def Qm (m x : ℕ) := GammaLaw.flux ((m:ℝ)/2) (val x/2)
def lowerFactor (m x : ℕ) := eLo x * coeff halfPiLo m
def upperFactor (m x : ℕ) := eHi x * coeff halfPiHi m

def le_flux (m x a b : ℕ) : Bool :=
  decide (x/256+1 ≤ D) && decide (E^m*upperFactor m x*b^2 ≤ x^m*(E*a)^2)
def flux_le (m x a b : ℕ) : Bool :=
  let k := lowerFactor m x
  decide (0 < k) && decide (x^m*(E*a)^2 ≤ E^m*k*b^2)

lemma Qm_pos {m x : ℕ} (hm : 0 < m) (hx : 0 < x) : 0 < Qm m x :=
  GammaLaw.flux_pos (by positivity) (half_pos (val_pos hx))

lemma eq_square {m x : ℕ} (hm : 0 < m) (hx : 0 < x) (a : ℕ) :
    ((x:ℝ)^m)*((E:ℝ)*a)^2 =
      ((E:ℝ)^m*((E:ℝ)^2*(exp (val x)*factor m))) * (Qm m x*a)^2 := by
  have he := flux_square hm (val_pos hx)
  unfold Qm
  rw [mul_pow (GammaLaw.flux _ _),show
    ((E:ℝ)^m*((E:ℝ)^2*(exp (val x)*factor m))) *
      ((GammaLaw.flux ((m:ℝ)/2) (val x/2))^2 * (a:ℝ)^2) =
      ((E:ℝ)^m * (GammaLaw.flux ((m:ℝ)/2) (val x/2)^2 * (exp (val x)*factor m))) *
        ((E:ℝ)*a)^2 by ring,he,val,div_pow,
    mul_div_cancel₀ _ (pow_pos base _).ne']

lemma factor_floor (m x : ℕ) :
    (lowerFactor m x:ℝ) ≤ (E:ℝ)^2 * (exp (val x)*factor m) := by
  have hh := mul_le_mul (lo_exp x) (factor_bounds m).1 (nn _) (exp_pos _).le
  change (eLo x:ℝ)/E*((coeff halfPiLo m:ℝ)/E) ≤ exp (val x)*factor m at hh
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos base base)] at hh
  rw [lowerFactor,Nat.cast_mul,sq,mul_comm _ (exp _ * _)]
  exact hh

lemma factor_ceil (m x : ℕ) (he : x/256+1 ≤ D) :
    (E:ℝ)^2 * (exp (val x)*factor m) ≤ (upperFactor m x:ℝ) := by
  have hh := mul_le_mul (hi_exp he) (factor_bounds m).2 (factor_pos _).le (nn _)
  change exp (val x)*factor m ≤ (eHi x:ℝ)/E*((coeff halfPiHi m:ℝ)/E) at hh
  rw [div_mul_div_comm,le_div_iff₀ (mul_pos base base)] at hh
  rw [upperFactor,Nat.cast_mul,sq,mul_comm _ (exp _ * _)]
  exact hh

theorem above_flux {m x a b : ℕ} (hm : 0 < m) (hx : 0 < x) (h : flux_le m x a b = true) :
    Qm m x * a ≤ b := by
  simp only [flux_le,Bool.and_eq_true,decide_eq_true_eq] at h
  have hk : 0 < (lowerFactor m x:ℝ) := by exact_mod_cast h.1
  have he : (x:ℝ)^m*((E:ℝ)*a)^2 ≤ (E:ℝ)^m * lowerFactor m x * (b:ℝ)^2 := by
    exact_mod_cast h.2
  rw [eq_square hm hx] at he
  have hh := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (factor_floor m x) (pow_pos base m).le) (sq_nonneg _)).trans he
  exact le_of_sq_le_sq ((mul_le_mul_iff_right₀ (mul_pos (pow_pos base _) hk)).mp hh)
    (Nat.cast_nonneg _)

theorem below_flux {m x a b : ℕ} (hm : 0 < m) (hx : 0 < x) (h : le_flux m x a b = true) :
    (b:ℝ) ≤ Qm m x * a := by
  simp only [le_flux,Bool.and_eq_true,decide_eq_true_eq] at h
  have he : (E:ℝ)^m * upperFactor m x * (b:ℝ)^2 ≤ (x:ℝ)^m*((E:ℝ)*a)^2 := by
    exact_mod_cast h.2
  rw [eq_square hm hx] at he
  have hh := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (factor_ceil m x h.1) (pow_pos base m).le) (sq_nonneg _)).trans he
  have hp := mul_pos (pow_pos base m)
    (mul_pos (sq_pos_of_pos base) (mul_pos (exp_pos (val x)) (factor_pos m)))
  exact le_of_sq_le_sq ((mul_le_mul_iff_right₀ hp).mp hh)
    (mul_nonneg (Qm_pos hm hx).le (Nat.cast_nonneg _))

end Enclose
end Subthree.Regular
