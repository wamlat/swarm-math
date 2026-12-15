import Subthree.RunMaskedScore

/-! The normalized difference between the open pivot and its score can be tested directly on retained rows. -/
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


lemma masked_pivot {T : R.Keeps i} {B : Ramsey.Box (R.graph G i)}
    (hs : B.score = (R.graph G i).value (.deleted j t) (R.kept G i T))
    (F : ℝ) (u v : Fin (R.x i).count) :
    B.pivot j F u v = R.maskedPivot j t F i T ((R.x i).rows u) ((R.x i).rows v) := by
  erw [Ramsey.Box.pivot,hs,masked_value G j t i T u v]
  simp only [maskedPivot,Colour.Adj,(R.x i).rows.injective.ne_iff]
  rfl

lemma masked_box {T : R.Keeps i} {B : Ramsey.Box (R.graph G i)}
    (hs : B.score = (R.graph G i).value (.deleted j t) (R.kept G i T)) (F : ℝ) :
    B.avg (fun u v => B.pivot j F u v - B.score u v) =
      Averaging.rect (R.rowWeights i) (R.rowWeights i) (R.corrected j t F i T)
        (R.rowSet i B.left) (R.rowSet i B.right) := by
  unfold Ramsey.Box.avg Averaging.rect rowSet
  erw [sum_image (R.x i).rows.injective.injOn]
  apply sum_congr rfl
  intro u _
  erw [sum_image (R.x i).rows.injective.injOn]
  apply sum_congr rfl
  intro v _
  dsimp only
  erw [masked_pivot hs F u v,hs,masked_value G j t i T u v]
  rfl

lemma masked_mass (B : Ramsey.Box (R.graph G i)) :
    B.mass = ES.mass (R.rowWeights i) (R.rowSet i B.left) *
      ES.mass (R.rowWeights i) (R.rowSet i B.right) := by
  rw [rowSet_mass G i B.left,rowSet_mass G i B.right]
  rfl

end Subthree.Run
