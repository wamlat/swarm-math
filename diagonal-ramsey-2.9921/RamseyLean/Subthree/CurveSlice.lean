import Subthree.MidpointCodes

/-! Scale intervals with an exactly representable midpoint. The
two denominators below have precision D squared. -/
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

structure Slice where
  l : ℕ
  r : ℕ
  m : ℕ

namespace Slice
variable (I : Slice)

structure Represents (s : Span) : Prop where
  left : s.c = val I.l
  right : s.d = val I.r
  mid : s.mid = val I.m

def radius := delta I.m I.l
def horizontal (f : Freq) := D^2-I.r*f.r
def diagonal (f : Freq) := Root.lo (I.horizontal f) (I.l*f.i)

variable {I} {s : Span} {f : Freq}

lemma Represents.radius_eq (h : I.Represents s) : s.radius = val I.radius := by
  rw [radius,← val_between,← h.mid,← h.left,abs_of_nonneg (sub_nonneg.mpr s.mid_mem.1),
    Span.mid,Span.radius]
  ring

lemma Represents.pos (h : I.Represents s) (hz : f.z.re ∈ Ico (0:ℝ) 1) :
    0 < I.horizontal f := by
  have he := s.D_pos hz
  rw [Span.D,sub_pos,h.right,Freq.re,val,val,div_mul_div_comm,
    div_lt_one (mul_pos D_pos D_pos),← sq] at he
  exact Nat.sub_pos_of_lt (by exact_mod_cast he)

lemma Represents.horizontal_eq (h : I.Represents s) (hz : f.z.re ∈ Ico (0:ℝ) 1) :
    (I.horizontal f:ℝ) = (D:ℝ)^2*s.D f.z := by
  have he : I.r*f.r < D^2 := by
    have ht := h.pos hz
    unfold horizontal at ht
    omega
  rw [horizontal,Nat.cast_sub he.le,Span.D,h.right,Freq.re,val,val]
  push_cast
  have hd := D_pos
  field_simp

lemma Represents.vertical_eq (h : I.Represents s) (f : Freq) :
    ((I.l*f.i:ℕ):ℝ) = (D:ℝ)^2*(s.c*f.z.im) := by
  rw [Nat.cast_mul,h.left,Freq.im,val,val]
  have hd := D_pos
  field_simp

lemma Represents.diagonal_le (h : I.Represents s) (hz : f.z.re ∈ Ico (0:ℝ) 1) :
    (I.diagonal f:ℝ) ≤ (D:ℝ)^2*s.E f.z := by
  apply le_of_sq_le_sq _ (by unfold Span.E; positivity)
  have he : (I.diagonal f:ℝ)^2 ≤ (I.horizontal f:ℝ)^2 + ((I.l*f.i:ℕ):ℝ)^2 := by
    unfold diagonal
    exact_mod_cast Root.lo_sq (I.horizontal f) (I.l*f.i)
  apply he.trans_eq
  rw [h.horizontal_eq hz,h.vertical_eq,Span.E,mul_pow ((D:ℝ)^2) (Real.sqrt _),
    Real.sq_sqrt (by positivity)]
  ring

end Slice

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
