import Subthree.WitnessProductTest

/-! Express any tested column weight times the row mass by the corresponding triple average. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def columnTest (i : ℕ) (l : Bool) (z : R.Col i → ℝ) (x : Outcome R i) :=
  d.A i x * (R.columnWeights l i).mean (fun y => d.column i l x y * z y)

def standardTest (i : ℕ) (l : Bool) (z : R.Col i → ℝ) (_ : Path R i) (u : R.Row i) (y : R.Col i) :=
  d.mass i u * d.mask i l y * z y

lemma column_identity (i : ℕ) (l : Bool) (law : Weights (Path R i)) (z : R.Col i → ℝ) :
    (experiment law).mean (d.columnTest i l z) =
      d.triple i l law (fun v u y =>
        d.partialWeight i l univ v u y * d.standardTest i l z v u y) := by
  rw [experiment,joint_mean]
  apply Ent.eq_mean
  intro v _
  unfold columnTest A
  simp only [← Weights.mean_right (d.σ i),← Weights.mean_scale (R.columnWeights l i)]
  rw [(choices R i).mean_comm (d.σ i)]
  apply Ent.eq_mean
  intro u _
  rw [(choices R i).mean_comm (R.columnWeights l i)]
  apply Ent.eq_mean
  intro y _
  simp only [← mul_assoc,Weights.mean_right]
  rw [d.conditional,goodMass,partialWeight,standardTest]
  change _ = hit (d.Good i v u) * d.whole i l v u y * _
  ring

lemma standard_mean (i : ℕ) (l : Bool) (law : Weights (Path R i)) (z : R.Col i → ℝ) :
    d.triple i l law (d.standardTest i l z) =
      d.barM i * (R.columnWeights l i).mean (fun y => d.mask i l y * z y) := by
  unfold triple Sampling.integral standardTest barM
  simp only [mul_assoc,Weights.mean_scale,Weights.mean_right,Weights.mean_const]


end DeletionWitness

end Subthree.Run
