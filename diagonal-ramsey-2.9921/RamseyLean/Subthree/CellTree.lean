import Subthree.Subcells

/-! A finite adaptive subdivision may split either side at an
arbitrary relative position. Only leaves have numerical obligations. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

structure Cut where
  mass : Bool
  u : ℝ
  hu : u ∈ Icc (0:ℝ) 1

namespace Cut
variable (a : Cut) (X : Cell)

def part (right : Bool) : Span :=
  if right then ⟨a.u,1,a.hu.1,a.hu.2,le_rfl⟩ else ⟨0,a.u,le_rfl,a.hu.1,a.hu.2⟩

def child (right : Bool) :=
  if a.mass then X.inMass (a.part right) else X.inScale (a.part right)

lemma cover {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : ∃ i, v ∈ (a.part i).region := by
  rcases le_total v a.u with h|h
  · exact ⟨false,hv.1,h⟩
  exact ⟨true,h,hv.2⟩

lemma child_cover {d : Data} (h : X.contains d) : ∃ i, (a.child X i).contains d := by
  obtain ⟨r,t,hr,ht,rfl⟩ := h
  unfold child
  split_ifs
  · obtain ⟨i,hi⟩ := a.cover hr
    exact ⟨i,X.contains_mass _ hi ht⟩
  obtain ⟨i,hi⟩ := a.cover ht
  exact ⟨i,X.contains_scale _ hr hi⟩

end Cut

def Check (p : Form) (h : ℝ) (N m : ℕ) (X Y : Cell) : Prop :=
  ∀ i j k l, (Arithmetic.unit m).v + cost p h N X Y ≤
    gridSum p (X.vertex i j) (Y.vertex k l) h N

inductive Tree (p : Form) (h : ℝ) (N m : ℕ) : Cell → Cell → Prop where
  | leaf {X Y} : Check p h N m X Y → Tree p h N m X Y
  | left {X Y} (a : Cut) : (∀ i, Tree p h N m (a.child X i) Y) → Tree p h N m X Y
  | right {X Y} (a : Cut) : (∀ i, Tree p h N m X (a.child Y i)) → Tree p h N m X Y

variable {X Y : Cell} {p : Form} {h : ℝ} {N m : ℕ} {d e : Data}

theorem Check.bound (c : Check p h N m X Y) (hh : 0 ≤ h) (hd : X.contains d)
    (he : Y.contains e) : (Arithmetic.unit m).v ≤ discrete p d e h N := by
  obtain ⟨r,t,hr,ht,rfl⟩ := hd
  obtain ⟨v,w,hv,hw,rfl⟩ := he
  exact (le_sub_iff_add_le.mpr (lower_corners hr ht hv hw c)).trans
    (lower_grid p X Y N hh hr ht hv hw)

theorem Tree.bound (c : Tree p h N m X Y) (hh : 0 ≤ h) (hd : X.contains d)
    (he : Y.contains e) : (Arithmetic.unit m).v ≤ discrete p d e h N := by
  induction c with
  | leaf h => exact h.bound hh hd he
  | left a _ ih =>
    obtain ⟨i,hi⟩ := a.child_cover _ hd
    exact ih i hi he
  | right a _ ih =>
    obtain ⟨i,hi⟩ := a.child_cover _ he
    exact ih i hd hi

end Cells

end Sampling

end Subthree.Marginal.Extreme
