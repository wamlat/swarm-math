import Subthree.PriceInequality
import Subthree.TangentTest

/-! Verified tests for a price with an arbitrary rational tilt
and a rational squared scale. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

open Set

def check (p : Point) (b u v : ℕ) :=
  fits (p.t.n*b/p.t.d+1) (E*(p.k.n*u)/(p.k.d*v))

theorem check_sound {p : Point} {b u v : ℕ} {a : ℝ} (ha : a^2 = (u:ℝ)/v)
    (h : check p b u v = true) : p.Fits a (val b) := by
  apply fit_point (nn _) _ _ h
  · apply le_trans _ (upper_div (p.t.n*b) p.t.d)
    rw [val,Q.v,Nat.cast_mul,div_mul_div_comm,div_div]
  rw [ha]
  apply le_trans (lower_frac _ _) _
  rw [Q.v,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

lemma line_bound {p : Q} {m x n b : ℕ} (hm : 0 < m) (hp : 0 < p.v)
    (h : tangent p m x n b = true) :
    (gammaFamily m hm).line p.v (val x/2)/p.v ≤ val b := by
  rw [GammaData.line,scale_sq hm]
  change (Qm m x + (GammaLaw.cdf ((m:ℝ)/2) (val x/2) - p.v) *
    (2/(m:ℝ)*(val x/2)-1))/p.v ≤ _
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : (2/(m:ℝ)*(val x/2)-1) * ((E:ℝ)*m) = (x:ℝ)-(E:ℝ)*m := by
    have := base
    rw [val]
    field_simp
  rw [div_le_iff₀ hp,mul_comm (val b),← mul_le_mul_iff_left₀ (mul_pos base hm'),
    add_mul,mul_assoc _ (2/(m:ℝ)*_-1),he]
  exact tangent_bound hm h

theorem small_point {p : Point} {m x n b : ℕ} (hm : 0 < m)
    (hp : p.p.v ∈ Ioo (0:ℝ) 1) (ht : tangent p.p m x n b = true)
    (h : check p b 2 m = true) :
    ∃ y : ℝ, 0 < y ∧ p.Fits (scale m) ((gammaFamily m hm).line p.p.v y / p.p.v) := by
  have hx : 0 < x := by
    simp only [tangent,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ht.1.1.1
  have hy := half_pos (val_pos hx)
  have hn := (gammaFamily m hm).theta_pos hp
  have hu : (scale m)^2 = ((2:ℕ):ℝ)/m := by rw [scale_sq hm,Nat.cast_ofNat]
  exact ⟨_,hy,p.smaller (hn.le.trans ((gammaFamily m hm).tangent hp hy))
    (line_bound hm hp.1 ht) (check_sound hu h)⟩

end Enclose
end Subthree.Regular
