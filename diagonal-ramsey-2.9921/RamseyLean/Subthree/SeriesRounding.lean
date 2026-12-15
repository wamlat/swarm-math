import Subthree.SeriesTail

/-! Round each exact integer ratio down once. The cost is at
most one unit in the fixed-point denominator. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

def chop (a b : ℕ) := a * D / b
def small (x : ℕ) := chop (num x) den

variable {b x : ℕ}

lemma chop_lo (a : ℕ) (hb : 0 < b) : val (chop a b) ≤ (a:ℝ)/b := by
  rw [val,div_le_div_iff₀ D_pos (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (a*D) b

lemma chop_hi (a : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ val (chop a b) + 1/(D:ℝ) := by
  rw [val,← add_div,div_le_div_iff₀ (by positivity) D_pos]
  have h := (Nat.lt_mul_div_succ (a*D) hb).le
  rw [mul_comm b] at h
  unfold chop
  exact_mod_cast h

lemma chop_error (a : ℕ) (hb : 0 < b) :
    |(a:ℝ)/b - val (chop a b)| ≤ 1/(D:ℝ) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (chop_lo a hb))]
  linarith only [chop_hi a hb]

lemma pos_den : 0 < den := by exact_mod_cast den_pos

lemma small_one (x : ℕ) : 1 ≤ val (small x) := by
  rw [val,one_le_div D_pos]
  have h : D ≤ num x * D / den :=
    (Nat.le_div_iff_mul_le pos_den).mpr ((mul_comm D den).trans_le (Nat.mul_le_mul_right D
      (num_lower x)))
  exact_mod_cast h

lemma small_error (hx : x ≤ 2*D) :
    |exp (val x) - val (small x)| ≤ 41/(D:ℝ) := by
  apply (abs_sub_le _ ((num x:ℝ)/den) _).trans
  exact (add_le_add (real_bound hx) (chop_error _ pos_den)).trans_eq (by ring)

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
