import Subthree.TileEntry

/-! The four corners of a rectangle share two log tables and one grid.
All raw coordinates, including those at frequency zero, are integers. -/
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

open Tables

structure Patch where
  a : Bool → ℕ
  b : Bool → ℕ
  c : Bool → ℕ
  data : Bool → ℕ

namespace Patch
variable (P : Patch) (G : Grid)

structure Fits (X : Cell) (n : ℕ) : Prop where
  grid : G.Valid n
  mesh : G.h ≤ 150
  mass : ∀ i, G.Bounded (P.a i) (P.b i)
  log : ∀ j, G.Known n (P.c j) (P.data j)
  corners : ∀ i j, X.vertex i j = ⟨val (P.a i),val (P.b i),val (P.c j)⟩

def samples (rev : Bool) (k : ℕ) (i j : Bool) :=
  G.sample rev (P.a i) (P.b i) (P.c j) (P.data j) k

def row (rev : Bool) (m f : ℕ → ℕ) (k : ℕ) :=
  Entry.make (P.samples G rev k) (fixed rev G.h k) (m k) (f k)

structure Control (X : Cell) (n : ℕ) (m f : ℕ → ℕ) : Prop where
  encloses : ∀ k ≤ n, X.Encloses (G.axis k) (val (m k))
  size : ∀ k ≤ n, val (m k) ≤ 30
  bound : ∀ k ≤ n, X.factor (G.axis k) ≤ val (f k)
  error : ∀ k ≤ n, val (f k) ≤ 2

variable {P G} {X : Cell} {n k : ℕ} {m f : ℕ → ℕ}

lemma Fits.shrink (h : P.Fits G X n) (hk : k ≤ n) : P.Fits G X k :=
  ⟨h.grid.shrink hk,h.mesh,h.mass,fun j => (h.log j).shrink hk,h.corners⟩

lemma Fits.small (h : P.Fits G X n) (hc : Control G X n m f) (rev : Bool)
    (hk : k ≤ n) : (P.row G rev m f k).Small :=
  Entry.make_small (fun i j => (h.log j).sample_small (h.mass i) h.grid h.mesh hk rev)
    (fixed_le h.mesh rev k) (hc.size k hk) (hc.error k hk)

theorem Fits.accurate (h : P.Fits G X n) (hc : Control G X n m f)
    (rev : Bool) (hk : k ≤ n) :
    Tables.Accurate (P.row G rev m f k).tile X (G.axis k) (G.factor rev k) := by
  have hz := h.grid.re_mem k
  apply Entry.make_ok ⟨le_trans (by norm_num) hz.1,lt_of_le_of_lt hz.2 (by norm_num)⟩
    _ _ (hc.encloses k hk) (hc.bound k hk)
  · rw [Grid.factor_norm]
    exact mult_le h.mesh _ _
  intro i j
  rw [h.corners]
  exact (h.log j).sample_error (h.mass i) h.grid h.mesh hk rev

end Patch

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
