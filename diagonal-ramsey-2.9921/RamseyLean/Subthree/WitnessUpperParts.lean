import Subthree.WitnessForecast

/-! Simultaneous one-sided block estimates for every fixed pivot multiplier in the unit interval. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def portion (i : ℕ) (l : Bool) (f : R.Row i → ℝ) (r : Round R i)
    (v : Path R i) (y : R.Col i) :=
  Sampling.block (slots R i) r v (fun x => f x * R.bias d.j d.t l i x y)

theorem upper_parts (l : Bool) : ∀ᶠ i in U, ∀ law, d.Ensemble i law →
    ∀ f : R.Row i → ℝ, (∀ v, f v ∈ Set.Icc (0:ℝ) 1) →
    risk law (R.columnWeights l i)
      (fun v y => ¬ ∀ r, d.portion i l f r v y ≤ eps (R.pwr i)^2) ≤
        d.upperError l (R.pwr i) := by
  filter_upwards [d.conditional_caps l] with i ht law hl f hf
  have hn := Nat.cast_pos.mp (R.pwr_pos i)
  have hc := R.hc
  apply upper_risk (k := rounds (R.pwr i)) (X := fun y x => f x * R.bias d.j d.t l i x y)
    hl.process (blockSize_pos hn) (by positivity : 0 < 1+1/R.c)
  · intro y x
    rw [abs_mul,abs_of_nonneg (hf x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf x).2).trans (d.bias_bound i l x y)
  intro τ hτ
  exact upper_mass (ht τ hτ f hf) (R.pwr_pos i) _


end DeletionWitness

end Subthree.Run
