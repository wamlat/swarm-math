import Subthree.ScaleRounding

/-! Exponentiate a nonnegative argument after dividing by 1024.
Two powers of 32 suffice. Round after each power. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

def raiseLo (x : ℕ) := x^32/E^31
def raiseHi (x : ℕ) := x^32/E^31+1
def eLo (x : ℕ) := raiseLo (raiseLo (E*poly (x/256)/den))
def eHi (x : ℕ) := raiseHi (raiseHi (E*upPoly (x/256+1)/upDen+1))

lemma raise_exact (x : ℕ) :
    ((x^32:ℕ):ℝ)/((E^31:ℕ):ℝ)/E = (val x)^32 := by
  rw [Nat.cast_pow,Nat.cast_pow,div_div,← pow_succ,val,div_pow]

lemma raise_lower (x : ℕ) : val (raiseLo x) ≤ (val x)^32 :=
  (lower_div _ _).trans_eq (raise_exact x)

lemma raise_upper (x : ℕ) : (val x)^32 ≤ val (raiseHi x) :=
  (raise_exact x).symm.trans_le (upper_div _ _)

lemma exp1024 (x : ℝ) : (exp (x/1024)^32)^32 = exp x := by
  rw [← exp_nat_mul,← exp_nat_mul]
  congr 1
  push_cast
  ring

lemma lo_exp (x : ℕ) : val (eLo x) ≤ exp (val x) := by
  have hg : val (x/256) / 4 ≤ val x/1024 := by
    have h := lower_div x 256
    norm_num [val,E] at h ⊢
    linarith only [h]
  have hh := (lower_frac (poly (x/256)) den).trans
    ((lower_poly _).trans (exp_le_exp.mpr hg))
  rw [← exp1024]
  exact (raise_lower _).trans (pow_le_pow_left₀ (nn _) ((raise_lower _).trans
    (pow_le_pow_left₀ (nn _) hh 32)) 32)

lemma hi_exp {x : ℕ} (hx : x/256+1 ≤ D) : exp (val x) ≤ val (eHi x) := by
  have hg : val x/1024 ≤ val (x/256+1) / 4 := by
    have h := upper_div x 256
    norm_num [val,E] at h ⊢
    linarith only [h]
  have hh := (exp_le_exp.mpr hg).trans ((upper_poly hx).trans (upper_frac _ _))
  rw [← exp1024]
  exact (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀
    (exp_pos _).le hh 32).trans (raise_upper _)) 32).trans (raise_upper _)

end Enclose
end Subthree.Regular
