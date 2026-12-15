import Subthree.MaskedCutLaws

/-! The two masked overlaps, their combined score and the open edge pivot in Section 33. -/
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

open Approximation
variable {L : Filter ℕ}

variable {i : ℕ} {F ε a : ℝ}


abbrev Keeps (R : Run P) (i : ℕ) := Bool → Finset (R.Col i)

def maskedX (R : Run P) (i : ℕ) (T : R.Keeps i) (j : Bool) :=
  Weighted.masked (R.columnWeights j i) ((R.x i).entries j) ((R.x i).factor j) (T j)

def maskedScore (R : Run P) (j : Bool) (t : ℝ) (i : ℕ) (T : R.Keeps i) (u v : R.Row i) :=
  R.maskedX i T j u v + t * R.maskedX i T (!j) u v

def maskedPivot (R : Run P) (j : Bool) (t F : ℝ) (i : ℕ) (T : R.Keeps i) (u v : R.Row i) :=
  if (R.rowColour i).Adj j u v then min 1 (exp (R.maskedScore j t i T u v) / F) else 0

def corrected (R : Run P) (j : Bool) (t F : ℝ) (i : ℕ) (T : R.Keeps i) (u v : R.Row i) :=
  R.maskedPivot j t F i T u v - R.maskedScore j t i T u v

def kept (R : Run P) (G : Bool → R.Scores) (i : ℕ) (T : R.Keeps i) (j : Bool) :
    Finset (Fin ((R.graph G i).columns j).m) :=
  (R.x i).keptIndex j (T j)

lemma masked_value (G : Bool → R.Scores) (j : Bool) (t : ℝ) (i : ℕ)
    (T : R.Keeps i) (u v : Fin (R.x i).count) :
    (R.graph G i).value (.deleted j t) (R.kept G i T) u v =
      R.maskedScore j t i T ((R.x i).rows u) ((R.x i).rows v) := by
  change Ramsey.Mode.eval (.deleted j t)
    (fun h => ((R.x i).col h).overlap ((R.x i).keptIndex h (T h)) u v) _ = _
  simp only [State.masked_transfer]
  rfl

end Subthree.Run
