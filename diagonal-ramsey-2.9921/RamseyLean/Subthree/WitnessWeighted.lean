import Subthree.WitnessGainLower

/-! Linear rules for averaging with the unnormalized row weights. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


variable (i : ℕ) (law : Weights (Path R i)) (f g : Outcome R i → R.Row i → ℝ) (a : ℝ)

lemma weighted_add :
    d.weighted i law (fun x u => f x u + g x u) = d.weighted i law f + d.weighted i law g := by
  simp only [weighted,mul_add,Weights.mean_add]

lemma weighted_sub :
    d.weighted i law (fun x u => f x u - g x u) = d.weighted i law f - d.weighted i law g := by
  simp only [weighted,mul_sub,Weights.mean_sub]

lemma weighted_scale :
    d.weighted i law (fun x u => a * f x u) = a * d.weighted i law f := by
  simp only [weighted,mul_left_comm _ a,Weights.mean_scale]

lemma weighted_const :
    d.weighted i law (fun _ _ => a) = a * (experiment law).mean (d.A i) := by
  rw [← d.weighted_one,← d.weighted_scale]
  simp only [mul_one]

lemma weighted_tuple (F : Outcome R i → ℝ) :
    d.weighted i law (fun x _ => F x) = (experiment law).mean fun x => d.A i x * F x := by
  simp only [weighted,A,Weights.mean_right]

lemma weighted_nonneg (hf : ∀ x u, 0 ≤ f x u) :
    0 ≤ d.weighted i law f :=
  (experiment law).mean_nonneg fun x => (d.σ i).mean_nonneg fun u =>
    mul_nonneg (d.W_range i x u).1 (hf x u)


end DeletionWitness

end Subthree.Run
