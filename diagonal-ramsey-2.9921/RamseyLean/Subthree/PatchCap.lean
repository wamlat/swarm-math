import Subthree.ReferenceIndex

/-! The complete modulus allowance at one frequency. The upper
bound is also capped by the uniform estimate on the strip. -/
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

namespace Patch
variable (P : Patch) (G : Grid)

def top (f : Bool → ℕ) := max (f false) (f true)
lemma top_le (f : Bool → ℕ) (i : Bool) : f i ≤ top f := by
  cases i
  · exact le_max_left _ _
  exact le_max_right _ _

def normAt (k : ℕ) (i j : Bool) :=
  Root.modulus (G.transform (P.a i) (P.b i) (P.c j) (P.data j) k)

def cap (k : ℕ) :=
  min (30*D) (4000000000000000000 + top fun i => top (P.normAt G (G.ref k) i))

lemma cap_le (k : ℕ) : val (P.cap G k) ≤ 30 := by
  apply (val_mono (min_le_left _ _)).trans
  norm_num [val,D]

variable {P G} {n : ℕ} {X : Cell}

theorem Fits.encloses (h : P.Fits G X n) (k : ℕ) (hk : k ≤ n) :
    X.Encloses (G.axis k) (val (P.cap G k)) := by
  intro i j
  have ht := (G.ref_le k).trans hk
  rw [h.corners,h.grid.refPoint_eq,← Grid.target_norm,cap,val_min]
  apply le_min
  · apply ((h.mass i).target_le h.grid ht (h.log j).1).trans
    norm_num [val,D]
  rw [val_add]
  apply (norm_le_norm_sub_add _
    (G.transform (P.a i) (P.b i) (P.c j) (P.data j) (G.ref k)).v).trans
  have he := (h.log j).error h.grid ht (h.mass i).allowed
  apply add_le_add (he.trans (by norm_num [val,D]))
  exact (Root.modulus_ok _).trans (val_mono ((top_le (P.normAt G (G.ref k) i) j).trans
    (top_le (fun u => top (P.normAt G (G.ref k) u)) i)))

theorem Fits.control (h : P.Fits G X n) {f : ℕ → ℕ}
    (hf : ∀ k ≤ n, X.factor (G.axis k) ≤ val (f k)) (hl : ∀ k ≤ n, val (f k) ≤ 2) :
    Control G X n (P.cap G) f :=
  ⟨h.encloses,fun k _ => P.cap_le G k,hf,hl⟩

end Patch

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
