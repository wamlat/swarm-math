import Subthree.ScaleRounding
import Subthree.GammaRatio

/-! Sweep from a terminal gamma ratio back to the desired shape.
The input x represents twice the argument on the fixed grid. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

def sweep (x m bump top : ℕ) : ℕ → ℕ
  | 0 => top
  | n+1 => E + x * sweep x (m+2) bump top n / (E*(m+2)) + bump

def low (x m n : ℕ) := sweep x m 0 0 n
def high (x m n : ℕ) := sweep x m 1 (E+E) n

lemma stage (x m a : ℕ) : ((x*a:ℕ):ℝ)/((E*(m+2):ℕ):ℝ)/E =
    (val x/2 / ((m:ℝ)/2+1)) * val a := by
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,val]
  have := base
  field_simp

lemma terminal {x m n : ℕ} (he : 2*x ≤ E*(m+2*n)) :
    2*(val x/2) ≤ (m:ℝ)/2+n := by
  have h := mono he
  rw [val_mul,val_one_mul] at h
  push_cast at h
  linarith only [h]

theorem sweep_sound {x m n : ℕ} (hm : 0 < m) (hx : 0 < x) (he : 2*x ≤ E*(m+2*n)) :
    val (low x m n) ≤ GammaLaw.ratio ((m:ℝ)/2) (val x/2) ∧
    GammaLaw.ratio ((m:ℝ)/2) (val x/2) ≤ val (high x m n) := by
  have hp := half_pos (val_pos hx)
  induction n generalizing m with
  | zero =>
    have ht := terminal he
    rw [Nat.cast_zero,add_zero] at ht
    have hh := GammaLaw.ratio_bounds (by positivity : 0 < (m:ℝ)/2) hp ht
    simpa [low,high,sweep,plus,Set.mem_Icc,one_add_one_eq_two] using hh
  | succ n ih =>
    have hc : 2*x ≤ E*(m+2+2*n) := by
      rw [show m+2+2*n = m+2*(n+1) by omega]
      exact he
    have h := ih (m := m+2) (by omega) hc
    have hq : (((m+2:ℕ):ℝ)/2) = (m:ℝ)/2+1 := by push_cast; ring
    rw [hq] at h
    have hf : 0 ≤ val x/2/((m:ℝ)/2+1) := by positivity
    have hl := lower_div (x*low x (m+2) n) (E*(m+2))
    have hu := upper_div (x*high x (m+2) n) (E*(m+2))
    rw [stage] at hl hu
    rw [GammaLaw.ratio_step (by positivity) hp]
    constructor
    · rw [low,sweep,add_zero,plus,val_base]
      exact add_le_add_right (hl.trans (mul_le_mul_of_nonneg_left h.1 hf)) _
    rw [high,sweep,add_assoc,plus,val_base]
    exact add_le_add_right ((mul_le_mul_of_nonneg_left h.2 hf).trans hu) _

end Enclose
end Subthree.Regular
