import Subthree.SeriesCombined

/-! A signed fixed-point coordinate uses a common bias. One
division following the subtraction suffices. -/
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

def center : ℕ := 32768*D
def read (a : ℕ) := ((a:ℝ) - center)/D
def down (a b r : ℕ) := (center*r+a-b)/r

lemma center_val : (center:ℝ) = 32768*(D:ℝ) := by simp [center]

lemma floor_val (a r : ℕ) (hr : 0 < r) :
    |(a:ℝ)/r - ((a/r:ℕ):ℝ)| ≤ 1 := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have he : ((a/r:ℕ):ℝ) ≤ (a:ℝ)/r := (le_div_iff₀ hp).mpr
    (by exact_mod_cast Nat.div_mul_le_self a r)
  rw [abs_of_nonneg (sub_nonneg.mpr he),sub_le_iff_le_add',div_le_iff₀ hp]
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hr).le

lemma down_error {a b r : ℕ} (hr : 0 < r) {v : ℝ} (hv : -32768 ≤ v)
    (he : v = ((a:ℝ)-b)/r/D) : |v - read (down a b r)| ≤ 1/(D:ℝ) := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hd := D_pos
  have hle : b ≤ center*r+a := by
    rw [he,le_div_iff₀ hd,le_div_iff₀ hp] at hv
    have : (b:ℝ) ≤ (center:ℝ)*r+a := by rw [center_val]; linarith only [hv]
    exact_mod_cast this
  have ha : v - read (down a b r) =
      ((((center*r+a-b:ℕ):ℝ)/r) - (((center*r+a-b)/r:ℕ):ℝ))/D := by
    rw [he,read,down,Nat.cast_sub hle,Nat.cast_add,Nat.cast_mul]
    field_simp
    ring
  rw [ha,abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right (floor_val _ r hr) hd.le

lemma decode_mul (x y j k : ℕ) :
    val x*(value y j - value y k) =
      (((x*part y j:ℕ):ℝ) - (x*part y k:ℕ))/den/D := by
  rw [val,value,value]
  push_cast
  ring

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
