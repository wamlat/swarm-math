import Subthree.WitnessActionLoss

/-! The mean excess over the linear action bound vanishes under the full two-stage row weight. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def weighted (i : ℕ) (law : Weights (Path R i)) (f : Outcome R i → R.Row i → ℝ) :=
  (experiment law).mean fun x => (d.σ i).mean fun u => d.W i x u * f x u

def over (i : ℕ) (l : Bool) (x : Outcome R i) (u : R.Row i) :=
  max (d.rowAction i l x u - d.capAction l * rounds (R.pwr i)) 0

theorem action_excess (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      d.weighted i law (d.over i l) ≤ d.actionLoss (R.pwr i) := by
  filter_upwards [d.high_risk l,d.action_size l] with i he hx law hl
  have hc := R.hc
  have hn : 0 ≤ d.envelope (R.pwr i) := (exp_pos _).le
  have hd : 0 ≤ d.actionBound (R.pwr i) := by unfold actionBound; positivity
  exact Growth.weighted_tail (d.W_range i) (mul_nonneg (d.capAction_nn l) (Nat.cast_nonneg _))
    hn hd hx (he law hl)

lemma weighted_mono (i : ℕ) (law : Weights (Path R i))
    {f g : Outcome R i → R.Row i → ℝ} (h : ∀ x u, f x u ≤ g x u) :
    d.weighted i law f ≤ d.weighted i law g :=
  (experiment law).mean_mono fun x => (d.σ i).mean_mono fun u =>
    mul_le_mul_of_nonneg_left (h x u) (d.W_range i x u).1

lemma weighted_one (i : ℕ) (law : Weights (Path R i)) :
    d.weighted i law (fun _ _ => 1) = (experiment law).mean (d.A i) := by
  unfold weighted A
  simp only [mul_one]


end DeletionWitness

end Subthree.Run
