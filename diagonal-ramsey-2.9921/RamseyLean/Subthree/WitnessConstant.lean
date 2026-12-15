import Subthree.WitnessMaskError

/-! The constant term costs a bounded amount. The linear mean is the response weighted by the selected edge multiplier. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


theorem constant_lower (l : Bool) : ∀ᶠ i in U, ∀ law : Weights (Path R i),
    -d.constantLoss ≤ law.mean (fun v =>
      d.evaluate i l (d.goodMass i v) (d.mask i l) (fun _ _ => 1)) := by
  filter_upwards [d.masked_row l] with i hh law
  rw [← law.mean_const (-d.constantLoss)]
  apply law.mean_mono
  intro v
  unfold evaluate Sampling.value
  rw [← (d.σ i).mean_const (-d.constantLoss)]
  apply (d.σ i).mean_mono
  intro u
  simp only [Sampling.weight,mul_one,mul_assoc,Weights.mean_scale]
  apply (abs_le.mp _).1
  rw [abs_mul,abs_of_nonneg (d.goodMass_mem i v u).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (d.goodMass_mem i v u).2).trans (hh u)

def weightedResponse (i : ℕ) (l : Bool) (g : R.Col i → ℝ) :=
  (d.σ i).mean fun u => (d.ρ i).mean fun v => d.K i u v * d.response i l g u v

lemma gain_eq (hi : d.Ready i) (l : Bool) (g : R.Col i → ℝ) :
    d.evaluate i l (d.mass i) g (d.gain i l) = d.weightedResponse i l g := by
  apply Ent.eq_mean
  intro u hu
  simp only [response,Ent.masked,← Weights.mean_scale (R.columnWeights l i)]
  rw [(d.ρ i).mean_comm (R.columnWeights l i) (fun v y =>
    d.K i u v * (g y * ((R.x i).entries l u y * R.bias d.j d.t l i v y)))]
  apply Ent.eq_mean
  intro y _
  rw [Sampling.weight]
  have he := d.kept_gain hi l u hu y
  rw [kept,Bulk.part] at he
  calc
    _ = (g y * (R.x i).entries l u y) * (d.mass i u * d.gain i l u y) := by ring
    _ = _ := by
      rw [← he,← Weights.mean_scale]
      exact Ent.eq_mean _ fun v _ => by ring


end DeletionWitness

end Subthree.Run
