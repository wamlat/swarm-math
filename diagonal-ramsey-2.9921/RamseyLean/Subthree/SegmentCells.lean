import Subthree.CornerSum

/-! Two initial rectangles cover an entire parameter segment,
including all endpoint and zero-variance cases. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

def Cell.contains (X : Cell) (d : Data) :=
  ∃ r t : ℝ, r ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc (0:ℝ) 1 ∧ d = X.point r t

lemma blend_exists {a b c : ℝ} (h : c ∈ Icc a b) :
    ∃ t ∈ Icc (0:ℝ) 1, c = blend t a b := by
  rcases (h.1.trans h.2).eq_or_lt with he | he
  · exact ⟨0,start,(le_antisymm (h.2.trans_eq he.symm) h.1).trans (blend_start _ _).symm⟩
  have hp := sub_pos.mpr he
  refine ⟨(c-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr h.1) hp.le,
    (div_le_one hp).mpr (sub_le_sub h.2 le_rfl)⟩,?_⟩
  unfold blend
  field_simp
  ring

structure Valid (R : Range) : Prop where
  total : R.L ≤ R.W
  cap : R.C ≤ 1

namespace Valid
variable {R : Range} (h : Valid R)
include h

def initial (h : Valid R) (fixed : Bool) : Cell :=
  let s : Span := ⟨0,R.C,le_rfl,R.cap,h.cap⟩
  if fixed then
    ⟨s,R.L,0,0,R.L,R.low,le_rfl,le_rfl,R.low,true,by simp⟩
  else
    ⟨s,0,R.L,0,R.W,le_rfl,R.low,le_rfl,R.low.trans h.total,false,by simp⟩

lemma cover {d : Data} (hd : Segment R d.a d.b d.c) : ∃ i : Bool, (h.initial i).contains d := by
  obtain ⟨a,b,c⟩ := d
  change Segment R a b c at hd
  obtain ⟨ha,hb,hc,he⟩ := hd
  obtain ⟨t,ht,rfl⟩ := blend_exists hc
  rcases he with ⟨rfl,he⟩ | he
  · obtain ⟨r,hr,rfl⟩ := blend_exists he
    refine ⟨false,r,t,hr,ht,?_⟩
    simp [initial,Cell.point,blend_const]
  obtain ⟨r,hr,hrb⟩ := blend_exists (show b ∈ Icc 0 R.L from ⟨hb,by linarith only [ha,he]⟩)
  have hra : a = blend r R.L 0 := by
    unfold blend at hrb ⊢
    linarith only [he,hrb]
  exact ⟨true,r,t,hr,ht,by rw [hra,hrb]; rfl⟩

end Valid

end Cells

end Sampling

end Subthree.Marginal.Extreme
