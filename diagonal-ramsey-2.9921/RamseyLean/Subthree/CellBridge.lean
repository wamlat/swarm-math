import Subthree.CellTree

/-! Each row can now be certified by four finite binary trees.
There is no mesh regularity assumption. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

open Arithmetic

def Covered {R S : Range} (hr : Valid R) (hs : Valid S) (p : Form) (h : ℝ) (N m : ℕ) :=
  ∀ i j, Tree p h N m (hr.initial i) (hs.initial j)

theorem Covered.floor {R S : Range} {hr : Valid R} {hs : Valid S}
    {p : Form} {h : ℝ} {N m : ℕ} (c : Covered hr hs p h N m) (hh : 0 ≤ h) :
    GridFloor R S p h N m := by
  intro d e hd he
  obtain ⟨i,hi⟩ := hr.cover hd
  obtain ⟨j,hj⟩ := hs.cover he
  exact (c i j).bound hh hi hj

lemma valid_wide (b : Band) : Valid (wide b) :=
  ⟨by cases b <;> norm_num [wide,Band.L],le_rfl⟩

lemma valid_narrow (b : Band) : Valid (narrow b) :=
  ⟨by cases b <;> norm_num [narrow,Band.L,Band.U],cap_high b⟩

lemma valid_unit : Valid unitRange := ⟨zero_le_one,le_rfl⟩
lemma valid_null : Valid nullRange := ⟨le_rfl,zero_le_one⟩

structure Bounds : Prop where
  pair : ∀ w, ∀ h : w ∈ pairs, Covered (valid_wide w.band) (valid_narrow w.band)
    (pairForm w h) pairStep 359 w.intermediate
  single : ∀ w, ∀ h : w ∈ solo, Covered valid_unit valid_null
    (soloForm w h) soloStep 1599 w.intermediate

theorem Bounds.grid (b : Bounds) : GridBounds :=
  ⟨fun w h => (b.pair w h).floor pair_mem.1.le,
   fun w h => (b.single w h).floor solo_mem.1.le⟩

end Cells

end Sampling

end Subthree.Marginal.Extreme

namespace Subthree
open Regular Numeric Marginal Marginal.Extreme

theorem of_cells (cells : Sampling.Cells.Bounds)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_discrete cells.grid build represent uses

end Subthree
