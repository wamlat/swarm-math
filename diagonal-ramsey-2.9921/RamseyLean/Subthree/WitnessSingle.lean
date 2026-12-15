import Subthree.WitnessWeights

/-! A single successive draw obeys the entropy, row, and column estimates of Section 37. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def Nearby (i : ℕ) (τ : Weights (R.Row i)) := Close τ (d.ρ i) (R.pwr i)

lemma entropy (h : d.Ready i) {τ : Weights (R.Row i)} (ht : d.Nearby i τ) :
    |τ.mean (fun v => (d.σ i).mean (edgeLog (d.K i) v)) -
      (d.ρ i).mean (fun v => (d.σ i).mean (edgeLog (d.K i) v))| ≤
        eps (R.pwr i) ^ 22 / d.ξ^2 :=
  (d.sees_log h).average (d.regular h) (Nat.cast_pos.mp (R.pwr_pos i)) (sq_pos_of_pos d.pos) ht

lemma row_energy (h : d.Ready i) {τ : Weights (R.Row i)} (ht : d.Nearby i τ) :
    (d.σ i).mean (fun u => (Features.expect τ (d.w i) u - 1)^2) ≤
        (eps (R.pwr i) ^ 22 / d.ξ^2)^2 := by
  apply le_trans _ ((d.sees_w h).energy (d.regular h) (Nat.cast_pos.mp (R.pwr_pos i))
    (sq_pos_of_pos d.pos) ht)
  exact le_of_eq (Ent.eq_mean _ fun u hu => by rw [d.w_mean h u hu])

lemma col_energy (h : d.Ready i) {τ : Weights (R.Row i)} (ht : d.Nearby i τ) (l : Bool) :
    (d.γ i l).mean (fun y => (Features.expect τ (d.H i l) y -
      Features.expect (d.ρ i) (d.H i l) y)^2) ≤ (eps (R.pwr i) ^ 22)^2 := by
  simpa only [div_one] using (d.sees_H i l).energy (d.regular h)
    (Nat.cast_pos.mp (R.pwr_pos i)) zero_lt_one ht

lemma w_variance (h : d.Ready i) :
    Variance (d.ρ i) (fun v => Pivot.scalar (d.σ i) (fun u => d.w i v u -
      Features.expect (d.ρ i) (d.w i) u)) (√(R.pwr i:ℝ)*(d.ξ^2)^2)⁻¹ :=
  (d.sees_w h).variance (d.regular h) (Nat.cast_pos.mp (R.pwr_pos i)) (sq_pos_of_pos d.pos)


end DeletionWitness

end Subthree.Run
