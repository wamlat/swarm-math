import Subthree.RunRectangleMixed

/-! Numbering the retained rows leaves the full score, weights and edge color unchanged. -/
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
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}


def labeled (R : Run P) (G : Bool → R.Scores) (i : ℕ) (j : Bool)
    (w v : Fin (R.x i).count) :=
  G j i ((R.x i).rows w) ((R.x i).rows v)

def graph (R : Run P) (G : Bool → R.Scores) (i : ℕ) :=
  (R.x i).frame (R.labeled G i)

def modeScore (R : Run P) (G : Bool → R.Scores) (m : Ramsey.Mode) (i : ℕ) (w v : R.Row i) :=
  m.eval (fun j => R.overlapScore j i w v) (fun j => G j i w v)

def fullBox (R : Run P) (G : Bool → R.Scores) (m : Ramsey.Mode) (i : ℕ)
    (A B : Finset (Fin (R.x i).count)) : Ramsey.Box (R.graph G i) :=
  ⟨A,B,(R.graph G i).value m (fun _ => univ)⟩

lemma full_value (G : Bool → R.Scores) (m : Ramsey.Mode) (i : ℕ) (w v : Fin (R.x i).count) :
    (R.graph G i).value m (fun _ => univ) w v =
      R.modeScore G m i ((R.x i).rows w) ((R.x i).rows v) := by
  change m.eval (fun j => ((R.x i).col j).overlap univ w v) _ = _
  simp only [State.transfer]
  rfl

def rowSet (R : Run P) (i : ℕ) (A : Finset (Fin (R.x i).count)) : Finset (R.Row i) :=
  A.image (R.x i).rows

lemma rowSet_mass (G : Bool → R.Scores) (i : ℕ) (A : Finset (Fin (R.x i).count)) :
    ES.mass (R.rowWeights i) (R.rowSet i A) = ∑ w ∈ A, (R.graph G i).p w := by
  rw [ES.mass,rowSet,sum_image (R.x i).rows.injective.injOn]
  rfl

end Subthree.Run
