import Subthree.PrefixTupleCount

/-! One masked rectangle in the actual Ramsey frame can be evaluated on the original row set with the original edge colour. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
variable {C : CountChoice R E} {J : JumpData d E Z}
variable {q k : ℕ} {j : Bool} {M t : ℝ} {B : Set (Fin k → Prefix.Space)}
variable {A : Set (Point (Pair R.Row))}
variable {r : ℕ} {h : q ≤ r} {T : Set (Fin k → Mark r)} {z : Reading}
variable {I K : Type} [Fintype I] [Fintype K] {Y : R.Keeps i} {L₀ : ℝ}

def rowBox (R : Run P) (G : Bool → R.Scores) (j : Bool) (t : ℝ) (i : ℕ)
    (Y : R.Keeps i) (A B : Finset (R.Row i)) : Ramsey.Box (R.graph G i) :=
  ⟨A.image (R.x i).rows.symm, B.image (R.x i).rows.symm,
    (R.graph G i).value (.deleted j t) (R.kept G i Y)⟩

def readingOn (R : Run P) (j : Bool) (t M : ℝ) (i : ℕ)
    (Y : R.Keeps i) (z : Reading) (w : Pair R.Row i) :=
  z.eval j M (R.edgeColour i w) (R.maskedScore j t i Y w.1 w.2)

lemma rowBox_valid (G : Bool → R.Scores) (j : Bool) (t : ℝ)
    (h : R.SmallDeletion i Y L₀) (A B : Finset (R.Row i)) :
    R.MaskedBox G j t L₀ i (R.rowBox G j t i Y A B) := ⟨Y,h,rfl⟩

lemma rowBox_value (G : Bool → R.Scores) (j : Bool) (t M : ℝ)
    (i : ℕ) (Y : R.Keeps i) (A B : Finset (R.Row i)) (z : Reading) :
    z.box j M (R.rowBox G j t i Y A B) =
      Averaging.rect (R.rowWeights i) (R.rowWeights i)
        (fun u v => R.readingOn j t M i Y z (u,v)) A B := by
  unfold Reading.box Ramsey.Box.avg Averaging.rect rowBox
  dsimp only
  erw [sum_image (R.x i).rows.symm.injective.injOn]
  apply sum_congr rfl
  intro u _
  erw [sum_image (R.x i).rows.symm.injective.injOn]
  apply sum_congr rfl
  intro v _
  erw [masked_value G j t i Y]
  have hp (u : Fin (R.x i).count) :
      (R.graph G i).p u = (R.rowWeights i).mass ((R.x i).rows u) := rfl
  have hc (x y : Fin (R.x i).count) :
      (R.graph G i).colour x y = R.edgeColour i ((R.x i).rows x,(R.x i).rows y) := rfl
  simp only [hp,hc,Equiv.apply_symm_apply]
  rfl

end Subthree.Run
