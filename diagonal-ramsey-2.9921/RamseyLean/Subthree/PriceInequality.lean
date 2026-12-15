import Subthree.PricePolynomial
import Subthree.RankPrice

/-! A single natural number inequality checks the logarithmic
cost. A larger argument and a smaller budget are safe. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

def fits (x y : ℕ) : Bool := decide (x < E) &&
  decide (E*den^4 ≤ (E-x)*(poly (x+y))^4)

lemma lower_exp (x : ℕ) : (poly x:ℝ)^4 / (den:ℝ)^4 ≤ exp (val x) := by
  have h := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) den_pos.le) (lower_poly x) 4
  rw [div_pow,← exp_nat_mul,show ((4:ℕ):ℝ)*(val x/4) = val x by push_cast; ring] at h
  exact h

lemma real_test {a b : ℝ} (ha : a < 1) (h : 1 ≤ (1-a)*exp (a+b)) : f a ≤ b := by
  have he := log_le_log zero_lt_one h
  rw [log_one,log_mul (sub_pos.mpr ha).ne' (exp_pos _).ne',log_exp] at he
  unfold f
  linarith only [he]

theorem fits_sound {x y : ℕ} (h : fits x y = true) : val x < 1 ∧ f (val x) ≤ val y := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  have hx : val x < 1 := (div_lt_one base).mpr (by exact_mod_cast h.1)
  have hh : (E:ℝ)*(den:ℝ)^4 ≤ ((E-x:ℕ):ℝ)*(poly (x+y):ℝ)^4 := by exact_mod_cast h.2
  refine ⟨hx,real_test hx ?_⟩
  have he : 1-val x = val (E-x) := by rw [minus h.1.le,val_base]
  rw [← plus]
  apply le_trans _ (mul_le_mul_of_nonneg_left (lower_exp (x+y)) (sub_nonneg.mpr hx.le))
  rw [he,val,div_mul_div_comm,le_div_iff₀ (mul_pos base (pow_pos den_pos _)),one_mul]
  exact hh

theorem fit_point {p : Point} {a b : ℝ} {x y : ℕ}
    (hb : 0 ≤ b) (hu : p.t.v*b ≤ val x) (hy : val y ≤ p.k.v*a^2)
    (h : fits x y = true) : p.Fits a b := by
  obtain ⟨hl,hc⟩ := fits_sound h
  exact ⟨hu.trans_lt hl,(f_mono (mul_nonneg p.t.nn hb) hu hl).trans (hc.trans hy)⟩

end Enclose
end Subthree.Regular
