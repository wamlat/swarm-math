import Subthree.WeightedGrid

/-! A common lower bound at all sixteen pairs of corners also
bounds the pairing of the two bilinear interpolants. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

def edge (i : Bool) : ℝ := if i then 1 else 0

def Cell.vertex (X : Cell) (i j : Bool) := X.point (edge i) (edge j)
def Cell.faces (X : Cell) (s r t : ℝ) := fun x => X.corners (Kernel.line s x) r t

lemma Cell.extend (X : Cell) {s r t : ℝ} (P : (ℝ → ℂ) → Prop)
    (hP : ∀ {u : ℝ}, u ∈ Icc (0:ℝ) 1 → ∀ {f g}, P f → P g → P (join u f g))
    (he : ∀ i j, P ((X.vertex i j).atFreq s))
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    P (X.faces s r t) :=
  hP hr (hP ht (he false false) (he false true)) (hP ht (he true false) (he true true))

variable {X Y : Cell} {p : Form} {h : ℝ} {N : ℕ} {r t v w : ℝ}

theorem lower_corners {K : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1)
    (he : ∀ i j k l, K ≤ gridSum p (X.vertex i j) (Y.vertex k l) h N) :
    K ≤ dot p h N (X.faces p.s r t) (Y.faces p.t v w) := by
  refine X.extend (fun f => K ≤ dot p h N f (Y.faces p.t v w)) ?_ ?_ hr ht
  · intro u hu f g hf hg
    rw [dot_left]
    exact le_blend hu hf hg
  intro i j
  refine Y.extend (fun g => K ≤ dot p h N ((X.vertex i j).atFreq p.s) g) ?_ ?_ hv hw
  · intro u hu f g hf hg
    rw [dot_right]
    exact le_blend hu hf hg
  intro k l
  exact (he i j k l).trans_eq (quad_grid N p _ _ h).symm

def cost (p : Form) (h : ℝ) (N : ℕ) (X Y : Cell) :=
  quad h N (fun x => lossAt p x X Y) + envelope p (h*N) X Y / (π*h*N)

theorem lower_grid (p : Form) (X Y : Cell) (N : ℕ) (hh : 0 ≤ h)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    dot p h N (X.faces p.s r t) (Y.faces p.t v w) - cost p h N X Y ≤
      discrete p (X.point r t) (Y.point v w) h N := by
  unfold cost discrete dot
  rw [← sub_sub, ← quad_sub, ← quad_grid]
  exact sub_le_sub (quad_mono N hh (fun x => cell_pair p x X Y hr ht hv hw))
    (div_le_div_of_nonneg_right (cell_envelope p _ X Y hr ht hv hw) (by positivity))

end Cells

end Sampling

end Subthree.Marginal.Extreme
