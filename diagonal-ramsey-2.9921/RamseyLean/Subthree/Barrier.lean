import Subthree.FeeCompare

/-! The normal comparison polynomial and its exact differential
inequality. No approximation of a normal quantile is used here. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set

namespace Barrier

def P (a z : ℝ) := 1 + a*z/3 + a^2*z^2/24 - a^2/9
def D (a z : ℝ) := a/3 + a^2*z/12
def V (a z : ℝ) := D a z - z * P a z
def W (a z : ℝ) := a^2/12 - P a z - z * D a z

variable {a z : ℝ}

lemma positive (ha : a^2 ≤ 1/3) : 0 < P a z := by
  unfold P
  linarith only [ha,sq_nonneg (a*z+4)]

set_option maxHeartbeats 800000 in
lemma algebra (ha : a^2 ≤ 1/3) : P a z * W a z - a * V a z + 1 ≤ 0 := by
  let u := a*z
  let L := a^2
  have hn : 0 ≤ L := sq_nonneg _
  calc
    _ = -(u^2)*((u+8/3)^2/192 + 1/54) +
        L*(19*u^2/864-u/18-1/36) - 7*L^2/324 := by
      unfold W V D P
      dsimp [u,L]
      ring
    _ ≤ -(u^2)/54 + 43*L*u^2/864 := by
      linarith only [mul_nonneg hn (sq_nonneg (u+1)),sq_nonneg L,
        mul_nonneg (sq_nonneg u) (sq_nonneg (u+8/3))]
    _ ≤ 0 := by
      have hl : L ≤ 1/3 := ha
      linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg u),sq_nonneg u]

lemma derivP (a z : ℝ) : HasDerivAt (P a) (D a z) z := by
  unfold P D
  convert ((((hasDerivAt_id' z).const_mul a).div_const 3).const_add 1 |>.add
    ((((hasDerivAt_id' z).pow 2).const_mul (a^2)).div_const 24) |>.sub_const (a^2/9)) using 1
  ring

lemma derivV (a z : ℝ) : HasDerivAt (V a) (W a z) z := by
  unfold V W
  convert (((((hasDerivAt_id' z).const_mul (a^2)).div_const 12).const_add (a/3)).sub
    ((hasDerivAt_id' z).mul (derivP a z))) using 1
  · rfl
  · ring

end Barrier
end Subthree.Regular
