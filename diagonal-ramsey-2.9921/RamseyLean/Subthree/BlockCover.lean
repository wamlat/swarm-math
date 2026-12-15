import Subthree.BlockCheck

/-! A binary subdivision may stop at a different frequency in each
leaf. Both integer blocks refer to that same cutoff. -/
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

def Ready (p : Form) (s n : ℕ) (rev : Bool) (X : Cell) (A : Block) : Prop :=
  ∃ U : Table, Decodes n rev A U ∧ ∀ k ≤ n,
    if rev then Second p (step s) X U k else First p (step s) X U k

def Leaf (p : Form) (s N m : ℕ) (X Y : Cell) : Prop :=
  ∃ n A B, 0 < n ∧ n ≤ N ∧
    Ready p s n false X A ∧ Ready p s n true Y B ∧ check s n m A B = true

inductive Cover (p : Form) (s N m : ℕ) : Cell → Cell → Prop where
  | leaf {X Y} : Leaf p s N m X Y → Cover p s N m X Y
  | left {X Y} (a : Cut) : (∀ i, Cover p s N m (a.child X i) Y) → Cover p s N m X Y
  | right {X Y} (a : Cut) : (∀ i, Cover p s N m X (a.child Y i)) → Cover p s N m X Y

variable {p : Form} {s N m : ℕ} {X Y : Cell} {d e : Data}

theorem Leaf.checked (h : Leaf p s N m X Y) (hs : 0 < s) (ht : N < 1600) :
    Checked p (step s) N m X Y := by
  obtain ⟨n,A,B,hn,hl,⟨U,ha,hx⟩,⟨V,hb,hy⟩,hc⟩ := h
  exact ⟨n,U,V,hn,hl,hx,hy,check_ok ha hb hs hn (hl.trans_lt ht) hc⟩

theorem Cover.floor (h : Cover p s N m X Y) (hs : 0 < s) (ht : N < 1600)
    (hd : X.contains d) (he : Y.contains e) :
    (Arithmetic.unit m).v ≤ discrete p d e (step s) N := by
  induction h with
  | leaf hh => exact (hh.checked hs ht).lower (by unfold step; positivity) hd he
  | left a _ ih =>
    obtain ⟨i,hi⟩ := a.child_cover _ hd
    exact ih i hi he
  | right a _ ih =>
    obtain ⟨i,hi⟩ := a.child_cover _ he
    exact ih i hd hi

end Packed

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme
