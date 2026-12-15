import Subthree.GammaSweep
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The squared normalizing factor for integer and half-integer
shapes. Squaring avoids all numerical square roots. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

def halfPiLo : ℕ := 1570796326794896619230000
def halfPiHi : ℕ := 1570796326794896619235000

lemma bounds_pi : val halfPiLo ≤ π/2 ∧ π/2 ≤ val halfPiHi := by
  norm_num [val,halfPiLo,halfPiHi,E]
  constructor
  · linarith only [Real.pi_gt_d20]
  linarith only [Real.pi_lt_d20]

def coeff (w : ℕ) : ℕ → ℕ
  | 0 => E
  | 1 => w
  | m+2 => (m+2)^2 * coeff w m

noncomputable def factor (m : ℕ) := (2:ℝ)^m * (Gamma ((m:ℝ)/2+1))^2

lemma factor_pos (m : ℕ) : 0 < factor m :=
  mul_pos (by positivity) (sq_pos_of_pos (Gamma_pos_of_pos (by positivity)))

lemma factor_one : factor 1 = π/2 := by
  rw [factor,Nat.cast_one,pow_one,Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
    Gamma_one_half_eq,mul_pow,Real.sq_sqrt pi_pos.le]
  ring

lemma factor_step (m : ℕ) : factor (m+2) = ((m:ℝ)+2)^2 * factor m := by
  rw [factor,factor,pow_add,Nat.cast_add,Nat.cast_ofNat,
    show ((m:ℝ)+2)/2 = (m:ℝ)/2+1 by ring,Gamma_add_one (by positivity)]
  ring

lemma factor_bounds (m : ℕ) :
    val (coeff halfPiLo m) ≤ factor m ∧ factor m ≤ val (coeff halfPiHi m) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [coeff,factor]
  | one => rw [coeff,coeff,factor_one]; exact bounds_pi
  | more m ih _ =>
    rw [factor_step,coeff,coeff,val_mul,val_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
    exact ⟨mul_le_mul_of_nonneg_left ih.1 (sq_nonneg _),
      mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)⟩

lemma flux_square {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    (GammaLaw.flux ((m:ℝ)/2) (x/2))^2 * (exp x * factor m) = x^m := by
  have hs : 0 < (m:ℝ)/2 := by positivity
  have hr : ((x/2)^((m:ℝ)/2))^2 = (x/2)^m := by
    rw [← rpow_mul_natCast (by positivity : 0 ≤ x/2)]
    norm_num
  have he : exp (-(x/2))^2 * exp x = 1 := by
    rw [sq,← exp_add,← exp_add,show -(x/2) + -(x/2) + x = 0 by ring,exp_zero]
  rw [GammaLaw.flux,← Gamma_add_one hs.ne',div_pow,mul_pow,hr,div_pow,factor]
  have hg := Gamma_pos_of_pos (show 0 < (m:ℝ)/2+1 by positivity)
  field_simp
  exact he

end Enclose
end Subthree.Regular
