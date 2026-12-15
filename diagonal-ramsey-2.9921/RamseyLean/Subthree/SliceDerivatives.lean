import Subthree.CrudeCode

/-! Combining the midpoint information with the estimates that hold
on the entire scale interval. -/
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

namespace Slice

variable (I : Slice) (f : Freq) (p : Point)

def b2 := if I.m = 0 then I.crude f 3 else
  min (I.crude f 3) (curvature f p I.m + 3*prod I.radius (I.crude f 4))
def b1 := if I.m = 0 then I.crude f 2 else
  min (I.crude f 2) (slope f p I.m + 2*prod I.radius (I.b2 f p))
def drift := prod I.radius (I.b1 f p)
def b0 := min (I.crude f 1) (moment p + I.drift f p)
def shift :=
  min (I.b0 f p + quot (prod (Root.hi f.r f.i) (Root.hi f.r f.i)) 2)
    (gap f p + I.drift f p)

variable {I f p} {s : Span}

lemma Represents.rmul {x : ℝ} {a : ℕ} (h : I.Represents s)
    (hx : x ≤ val a) : s.radius*x ≤ val (prod I.radius a) := by
  apply (mul_le_mul_of_nonneg_left hx s.radius_nn).trans
  rw [h.radius_eq]
  exact val_prod _ _

lemma mid_test (h : I.Represents s) : (0 < s.mid) ↔ I.m ≠ 0 := by
  rw [h.mid,val,lt_div_iff₀ D_pos,zero_mul,Nat.cast_pos,Nat.pos_iff_ne_zero]

namespace Represents
variable (h : I.Represents s) (hg : Good f p I.m)
include h hg

lemma b2_ok : s.B2 f.z ≤ val (I.b2 f p) := by
  rw [Span.B2,b2]
  split_ifs with ht hm hm
  · exact ((mid_test h).mp ht hm).elim
  · rw [val_min,val_add,val_scale,Nat.cast_ofNat,h.mid]
    exact min_le_min (h.crude_ok hg.strip 3) (add_le_add (hg.curvature_ok (h.mid ▸ ht))
      (mul_le_mul_of_nonneg_left (h.rmul (h.crude_ok hg.strip 4)) (by norm_num)))
  · exact h.crude_ok hg.strip 3
  exact (ht ((mid_test h).mpr hm)).elim

lemma b1_ok : s.B1 f.z ≤ val (I.b1 f p) := by
  rw [Span.B1,b1]
  split_ifs with ht hm hm
  · exact ((mid_test h).mp ht hm).elim
  · rw [val_min,val_add,val_scale,Nat.cast_ofNat,h.mid]
    exact min_le_min (h.crude_ok hg.strip 2) (add_le_add (hg.slope_ok (h.mid ▸ ht))
      (mul_le_mul_of_nonneg_left (h.rmul (h.b2_ok hg)) (by norm_num)))
  · exact h.crude_ok hg.strip 2
  exact (ht ((mid_test h).mpr hm)).elim

end Represents

end Slice

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
