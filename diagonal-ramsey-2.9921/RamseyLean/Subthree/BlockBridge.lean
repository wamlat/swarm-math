import Subthree.BlockCover

/-! For a range with lower endpoint zero the constant-variance
piece is already on the other segment. This includes the inactive
side of every one-variable row. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Tables

namespace Packed

variable {R S : Range}

def needed (R : Range) (i : Bool) := i = false ∨ 0 < R.L

lemma initial_cover (hr : Valid R) {d : Data} (hd : Segment R d.a d.b d.c) :
    ∃ i, needed R i ∧ (hr.initial i).contains d := by
  rcases R.low.eq_or_lt with h|h
  · obtain ⟨a,b,c⟩ := d
    change Segment R a b c at hd
    obtain ⟨ha,hb,hc,he⟩ := hd
    have hm : a = 0 ∧ b ∈ Icc R.L R.W := by
      rcases he with he|he
      · exact he
      have hk := hr.total
      exact ⟨by linarith,by constructor <;> linarith⟩
    obtain ⟨rfl,hm⟩ := hm
    obtain ⟨r,hu,rfl⟩ := blend_exists hm
    obtain ⟨t,ht,rfl⟩ := blend_exists hc
    refine ⟨false,Or.inl rfl,r,t,hu,ht,?_⟩
    simp [Valid.initial,Cell.point,blend_const]
  obtain ⟨i,hi⟩ := hr.cover hd
  exact ⟨i,Or.inr h,hi⟩

def Proved (hr : Valid R) (hs : Valid S) (p : Form) (s N m : ℕ) : Prop :=
  ∀ i j, needed R i → needed S j → Cover p s N m (hr.initial i) (hs.initial j)

theorem Proved.floor {hr : Valid R} {hs : Valid S} {p : Form} {s N m : ℕ}
    (hp : Proved hr hs p s N m) (hz : 0 < s) (hn : N < 1600) :
    GridFloor R S p (step s) N m := by
  intro d e hd he
  obtain ⟨i,hi,hx⟩ := initial_cover hr hd
  obtain ⟨j,hj,hy⟩ := initial_cover hs he
  exact (hp i j hi hj).floor hz hn hx hy

structure Bounds : Prop where
  pair : ∀ w, ∀ h : w ∈ pairs, Proved (valid_wide w.band) (valid_narrow w.band)
    (pairForm w h) 92 359 w.intermediate
  single : ∀ w, ∀ h : w ∈ solo, Proved valid_unit valid_null
    (soloForm w h) 145 1599 w.intermediate

theorem Bounds.grid (b : Bounds) : GridBounds := by
  constructor
  · intro w h
    have he := (b.pair w h).floor (by decide) (by decide)
    simpa only [step,Nat.cast_ofNat,Arithmetic.pairStep] using he
  intro w h
  have he := (b.single w h).floor (by decide) (by decide)
  simpa only [step,Nat.cast_ofNat,Arithmetic.soloStep] using he

end Packed

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme

namespace Subthree
open Regular Numeric Marginal Marginal.Extreme

theorem of_blocks (blocks : Sampling.Cells.Tables.Packed.Bounds)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_discrete blocks.grid build represent uses

end Subthree
