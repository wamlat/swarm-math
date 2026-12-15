import Subthree.DerivativeNorm

/-! Upward rounding with one fixed working denominator. -/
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

namespace Vertex

namespace Curve

def quot (a b : ℕ) := a/b+1
def prod (a b : ℕ) := quot (a*b) D
def ratio (a b : ℕ) := quot (D*a) b

lemma val_scale (r x : ℕ) : val (r*x) = r*val x := by
  rw [val,val,Nat.cast_mul,mul_div_assoc]

lemma val_strict {a : ℕ} (ha : 0 < a) : 0 < val a := div_pos (by positivity) D_pos

lemma val_quot (a b : ℕ) : ((a:ℝ)/b)/D ≤ val (quot a b) := by
  apply div_le_div_of_nonneg_right _ D_pos.le
  by_cases h : b = 0
  · rw [h,Nat.cast_zero,div_zero]
    exact Nat.cast_nonneg _
  rw [quot,Nat.cast_add,Nat.cast_one]
  exact (Round.floor_bounds a b (Nat.pos_of_ne_zero h)).2

lemma val_ratio (a b : ℕ) : (a:ℝ)/b ≤ val (ratio a b) := by
  apply le_trans _ (val_quot (D*a) b)
  rw [Nat.cast_mul,mul_div_assoc,mul_div_cancel_left₀ _ D_pos.ne']

lemma ratio_le (a b : ℕ) : val a/val b ≤ val (ratio a b) := by
  rw [val,val,div_div_div_cancel_right₀ D_pos.ne']
  exact val_ratio _ _

lemma val_prod (a b : ℕ) : val a*val b ≤ val (prod a b) := by
  apply le_trans _ (val_quot (a*b) D)
  rw [val,val,Nat.cast_mul,div_mul_div_comm,div_div]

lemma val_sq (a : ℕ) : val a^2 ≤ val (prod a a) := by rw [sq]; exact val_prod _ _

lemma val_power (a n : ℕ) : val a^n ≤ val (ratio (a^n) (D^n)) := by
  rw [val,div_pow,← Nat.cast_pow,← Nat.cast_pow]
  exact val_ratio _ _

lemma val_between (x y : ℕ) : |val x-val y| = val (delta x y) := by
  rw [val,val,← sub_div,abs_div,abs_of_pos D_pos,distance,val]

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
