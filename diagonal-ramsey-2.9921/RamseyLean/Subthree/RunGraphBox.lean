import Subthree.RunGraphFrame

/-! The two finite rectangle sums agree under the enumeration of retained rows. -/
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


lemma full_hit (G : Bool → R.Scores) (m : Ramsey.Mode) (M : ℝ)
    (i : ℕ) (A B : Finset (Fin (R.x i).count)) :
    (R.fullBox G m i A B).hit m.which M =
      rect (R.rowWeights i) (R.rowWeights i) (R.hitScore m.which (R.modeScore G m) M i)
        (R.rowSet i A) (R.rowSet i B) := by
  rw [Averaging.rect,rowSet,rowSet,sum_image (R.x i).rows.injective.injOn]
  unfold Ramsey.Box.hit Ramsey.Box.avg
  apply sum_congr rfl
  intro w _
  rw [sum_image (R.x i).rows.injective.injOn]
  apply sum_congr rfl
  intro v _
  simp only [fullBox]
  rw [full_value G m i w v]
  rfl

lemma full_mass (G : Bool → R.Scores) (m : Ramsey.Mode)
    (i : ℕ) (A B : Finset (Fin (R.x i).count)) :
    (R.fullBox G m i A B).mass =
      ES.mass (R.rowWeights i) (R.rowSet i A) * ES.mass (R.rowWeights i) (R.rowSet i B) := by
  rw [rowSet_mass G,rowSet_mass G]
  rfl

end Subthree.Run
