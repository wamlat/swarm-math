import Subthree.SliceContrast

/-! Both interpolation contributions are evaluated with a single
division by the shared denominator. -/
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

def expense (b c d m u v : ℕ) :=
  quot (D^2*b^2*c^2 + d^2*(2*D^2*m*v+(m*u)^2)) (8*D^5)

lemma expense_ok (b c d m u v : ℕ) :
    val b^2*val c^2/8 + val d^2*(2*val m*val v+(val m*val u)^2)/8 ≤
      val (expense b c d m u v) := by
  apply le_trans _ (val_quot _ _)
  unfold val
  push_cast
  have hd := D_pos
  field_simp
  exact le_of_eq (by ring)

namespace Slice

def allowance (I : Slice) (f : Freq) (p : Point) (b a : ℕ) (fixed : Bool) :=
  min (2*D) (expense (delta a b) (I.direction f p fixed) (delta I.r I.l)
    (max b a) (I.b1 f p) (I.b2 f p))

lemma allowance_le (I : Slice) (f : Freq) (p : Point) (b a : ℕ) (fixed : Bool) :
    val (I.allowance f p b a fixed) ≤ 2 :=
  val_bound (min_le_left _ _)

variable {I : Slice} {f : Freq} {p : Point} {X : Cell} {a b : ℕ}

lemma scale_mono (h : I.Represents X.scale) (hg : Good f p I.m) :
    2*X.m*X.scale.B2 f.z + (X.m*X.scale.B1 f.z)^2 ≤
      2*X.m*val (I.b2 f p) + (X.m*val (I.b1 f p))^2 := by
  have hm := X.m_nn
  exact add_le_add (mul_le_mul_of_nonneg_left (h.b2_ok hg) (by positivity))
    (pow_le_pow_left₀ (mul_nonneg hm (X.scale.B1_ok hg.strip).nn)
      (mul_le_mul_of_nonneg_left (h.b1_ok hg) hm) 2)

lemma delta_sq (a b : ℕ) : (val a - val b)^2 = val (delta a b)^2 := by
  rw [← val_between,sq_abs]

theorem allowance_ok (h : I.Represents X.scale) (hg : Good f p I.m)
    (hb : X.b = val b) (ha : X.b' = val a) :
    X.factor f.z ≤ val (I.allowance f p b a X.fixed) := by
  rw [Cell.factor,allowance,val_min,val_scale,Nat.cast_ofNat,Round.val_one,mul_one]
  apply min_le_min le_rfl
  apply le_trans _ (expense_ok _ _ _ _ _ _)
  have hm : X.m = val (max b a) := by rw [Cell.m,hb,ha,val_max]
  rw [Cell.massCost,Cell.scaleCost,hb,ha,h.left,h.right,delta_sq,delta_sq,← hm]
  have hd := direction_ok h hg
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd.1 hd.2 2) (sq_nonneg _)) (by norm_num))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (scale_mono h hg)
      (sq_nonneg _)) (by norm_num))

end Slice

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
