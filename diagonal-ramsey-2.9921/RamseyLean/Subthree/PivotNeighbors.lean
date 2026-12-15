import Subthree.RunStartPayment

/-! The surviving column domain after an ordered clique of pivots. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Frob.Residual Frob.Residual.Pivot
open Overlaps.Cert (Arm Seed Feature factor allowed)
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} {P : Plan s}
  {Y Z Y' Z' : Finset V} {r t : ℕ} {a b : Seed V} {C : Colour V} {K : Scale P}

variable {k : ℕ} {j : Bool}

def OrderedClique (C : Colour V) (j : Bool) (v : Fin k → V) :=
  ∀ a b, a ≠ b → C.Adj j (v a) (v b)

def neighbors (C : Colour V) (Y : Finset V) (j : Bool) (v : Fin k → V) :=
  Y.filter fun w => ∀ l, C.Adj j w (v l)

omit [Fintype V] in
lemma mem_neighbors {w : V} {v : Fin k → V} :
    w ∈ neighbors C Y j v ↔ w ∈ Y ∧ ∀ l, C.Adj j w (v l) := mem_filter

omit [Fintype V] in
lemma neighbors_empty (C : Colour V) (Y : Finset V) (j : Bool) (v : Fin 0 → V) :
    neighbors C Y j v = Y := by
  ext w
  simp [mem_neighbors]

omit [Fintype V] in
lemma neighbors_next (C : Colour V) (Y : Finset V) (j : Bool) (v : Fin (k+1) → V) :
    neighbors C Y j v = neighbors C (C.cut Y j (v 0)) j (fun l : Fin k => v l.succ) := by
  ext w
  simp only [mem_neighbors,Colour.cut,mem_filter]
  simp only [Fin.forall_fin_succ,Colour.Adj,and_assoc]

omit [Fintype V] [DecidableEq V] in
lemma OrderedClique.tail {v : Fin (k+1) → V} (h : OrderedClique C j v) :
    OrderedClique C j (fun l : Fin k => v l.succ) :=
  fun a b hab => h a.succ b.succ (fun he => hab (Fin.succ_inj.mp he))

end Subthree
