import Subthree.SegmentCells

/-! Restricting the mass or scale coordinate to a subinterval
preserves the two possible affine laws on the masses. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

lemma blend_comp (a b t u v : ℝ) :
    blend t (blend u a b) (blend v a b) = blend (blend t u v) a b := by
  unfold blend
  ring

lemma blend_order {a b u v : ℝ} (hu : u ≤ v) (ha : a ≤ b) : blend u a b ≤ blend v a b := by
  unfold blend
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha)]

lemma Span.lo01 (s : Span) : s.c ∈ Icc (0:ℝ) 1 := ⟨s.low,s.le.trans s.high⟩
lemma Span.hi01 (s : Span) : s.d ∈ Icc (0:ℝ) 1 := ⟨s.low.trans s.le,s.high⟩

namespace Cell
variable (X : Cell) (s : Span)

def inMass : Cell where
  scale := X.scale
  a := blend s.c X.a X.a'
  b := blend s.c X.b X.b'
  a' := blend s.d X.a X.a'
  b' := blend s.d X.b X.b'
  ha := le_blend s.lo01 X.ha X.ha'
  hb := le_blend s.lo01 X.hb X.hb'
  ha' := le_blend s.hi01 X.ha X.ha'
  hb' := le_blend s.hi01 X.hb X.hb'
  fixed := X.fixed
  law := by
    have h := X.law
    split_ifs at h ⊢
    · unfold blend
      linear_combination (s.d-s.c)*h
    rw [h,blend_const,blend_const]

def inScale : Cell :=
  { X with scale :=
    ⟨blend s.c X.scale.c X.scale.d, blend s.d X.scale.c X.scale.d,
      le_blend s.lo01 X.scale.low (X.scale.low.trans X.scale.le),
      blend_order s.le X.scale.le,
      blend_le s.hi01 (X.scale.le.trans X.scale.high) X.scale.high⟩ }

lemma point_mass (r t : ℝ) :
    (X.inMass s).point r t = X.point (blend r s.c s.d) t := by
  simp only [inMass,point,blend_comp]

lemma point_scale (r t : ℝ) :
    (X.inScale s).point r t = X.point r (blend t s.c s.d) := by
  simp only [inScale,point,blend_comp]

lemma contains_mass {r t : ℝ} (hr : r ∈ s.region) (ht : t ∈ Icc (0:ℝ) 1) :
    (X.inMass s).contains (X.point r t) := by
  obtain ⟨u,hu,rfl⟩ := blend_exists hr
  exact ⟨u,t,hu,ht,(X.point_mass s u t).symm⟩

lemma contains_scale {r t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ s.region) :
    (X.inScale s).contains (X.point r t) := by
  obtain ⟨u,hu,rfl⟩ := blend_exists ht
  exact ⟨r,u,hr,hu,(X.point_scale s r u).symm⟩

end Cell

end Cells

end Sampling

end Subthree.Marginal.Extreme
