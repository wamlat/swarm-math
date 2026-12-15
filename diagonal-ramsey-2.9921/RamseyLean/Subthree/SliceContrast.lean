import Subthree.SliceDerivatives

/-! The mass direction uses the difference from the Gaussian
quadratic when the total variance is held fixed. -/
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

lemma val_div (a b : ℕ) : val a / b ≤ val (quot a b) := by
  rw [val,div_right_comm]
  exact val_quot _ _

lemma square_ok {x : ℝ} {a : ℕ} (hx : 0 ≤ x) (ha : x ≤ val a) :
    x^2 ≤ val (prod a a) :=
  (pow_le_pow_left₀ hx ha 2).trans (val_sq a)

namespace Slice
variable {I : Slice} {s : Span} {f : Freq} {p : Point}

def direction (I : Slice) (f : Freq) (p : Point) (b : Bool) :=
  if b then I.shift f p else I.b0 f p

namespace Represents
variable (h : I.Represents s) (hg : Good f p I.m)
include h hg

lemma drift_ok : s.radius*s.B1 f.z ≤ val (I.drift f p) :=
  h.rmul (h.b1_ok hg)

lemma b0_ok : s.B0 f.z ≤ val (I.b0 f p) := by
  rw [Span.B0,b0,val_min,val_add,h.mid]
  exact min_le_min (h.crude_ok hg.strip 1) (add_le_add hg.moment_ok (h.drift_ok hg))

lemma shift_ok : s.contrast f.z ≤ val (I.shift f p) := by
  rw [Span.contrast,shift,val_min,val_add,val_add,h.mid]
  apply min_le_min _ (add_le_add hg.gap_ok (h.drift_ok hg))
  apply add_le_add (h.b0_ok hg)
  apply le_trans _ (val_div _ _)
  rw [Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (square_ok (norm_nonneg _) (Root.freq_ok f)) (by norm_num)

end Represents

lemma direction_ok {X : Cell} (h : I.Represents X.scale) (hg : Good f p I.m) :
    0 ≤ X.C f.z ∧ X.C f.z ≤ val (I.direction f p X.fixed) := by
  rw [Cell.C,direction]
  split
  · exact ⟨(norm_nonneg _).trans (X.scale.contrast_ok hg.strip X.scale.mid_mem),h.shift_ok hg⟩
  exact ⟨(norm_nonneg _).trans (X.scale.B0_ok hg.strip X.scale.mid_mem),h.b0_ok hg⟩

end Slice

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
