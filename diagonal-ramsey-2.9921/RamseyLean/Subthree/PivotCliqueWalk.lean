import Subthree.PivotNeighbors

/-! Ordered monochromatic cliques in the initial intersection give allowed histories of either color. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Frob.Residual Frob.Residual.Pivot
open Overlaps.Cert (Arm Seed Feature factor allowed)
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} {P : Plan s}
  {Y Z Y' Z' : Finset V} {r t : ℕ} {a b : Seed V} {C : Colour V} {K : Scale P}

variable {k : ℕ} {j : Bool}

omit [Fintype V] in
theorem OrderedClique.red {v : Fin k → V} (h : OrderedClique C true v)
    (hy : ∀ l, v l ∈ Y) (hz : ∀ l, v l ∈ Z) :
    Walk C Y Z (neighbors C Y true v) Z k 0 := by
  induction k generalizing Y with
  | zero => rw [neighbors_empty]; exact .stop _ _
  | succ k ih =>
    rw [neighbors_next]
    apply Walk.red (hy 0) (hz 0)
    exact ih h.tail (fun l => mem_filter.mpr ⟨hy _,h _ _ (Fin.succ_ne_zero l)⟩)
      (fun _ => hz _)

omit [Fintype V] in
theorem OrderedClique.blue {v : Fin k → V} (h : OrderedClique C false v)
    (hy : ∀ l, v l ∈ Y) (hz : ∀ l, v l ∈ Z) :
    Walk C Y Z Y (neighbors C Z false v) 0 k := by
  induction k generalizing Z with
  | zero => rw [neighbors_empty]; exact .stop _ _
  | succ k ih =>
    rw [neighbors_next]
    apply Walk.blue (hy 0) (hz 0)
    exact ih h.tail (fun _ => hy _)
      (fun l => mem_filter.mpr ⟨hz _,h _ _ (Fin.succ_ne_zero l)⟩)

end Subthree
