import Subthree.PivotNeighborSupport

/-! Interpreting cliques of retained rows as histories in the original color graph. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {G J : ∀ i, R.Row i → ℝ}

def vertices (R : Run P) (i : ℕ) (v : R.Tuple k i) (l : Fin k) : (R.x i).V := (v l).val

def clique (R : Run P) (j : Bool) (i : ℕ) (v : R.Tuple k i) :=
  OrderedClique (R.x i).C j (R.vertices i v)

def remaining (R : Run P) (j : Bool) (i : ℕ) (v : R.Tuple k i) (w : R.Row i) :=
  survives (R.x i).C j (R.vertices i v) w.val

lemma vertices_mem (R : Run P) (i : ℕ) (v : R.Tuple k i) (l : Fin k) :
    R.vertices i v l ∈ (R.x i).Y ∧ R.vertices i v l ∈ (R.x i).Z :=
  (R.x i).in_domains (v l)

lemma red_walk {i : ℕ} {v : R.Tuple k i} (h : R.clique true i v) :
    Walk (R.x i).C (R.x i).Y (R.x i).Z
      (neighbors (R.x i).C (R.x i).Y true (R.vertices i v)) (R.x i).Z k 0 :=
  OrderedClique.red h (fun l => (R.vertices_mem i v l).1) (fun l => (R.vertices_mem i v l).2)

lemma blue_walk {i : ℕ} {v : R.Tuple k i} (h : R.clique false i v) :
    Walk (R.x i).C (R.x i).Y (R.x i).Z (R.x i).Y
      (neighbors (R.x i).C (R.x i).Z false (R.vertices i v)) 0 k :=
  OrderedClique.blue h (fun l => (R.vertices_mem i v l).1) (fun l => (R.vertices_mem i v l).2)

end Subthree.Run
