import Subthree.SamplingForecastTail

/-! The Section 36 upper test persists under all the changes of law used by the clique sampler. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def changedLevel (l : Bool) (n : ℕ) :=
  Ent.logBound (s.price l) R.δ ((eps n^6)⁻¹ + R.chosenRate d.ξ d.exponent n)

lemma changed_degree (l : Bool) : Degree (d.changedLevel l) (1/2) :=
  (((eps_inv_degree 6).weaken (by norm_num : (1/100:ℝ)*(6:ℕ) ≤ 1/2)).add
    (R.chosenRate_degree _ _)).logBound (by norm_num) _ _

lemma conditional_caps (l : Bool) : ∀ᶠ i in U,
    ∀ τ, Ent.Density τ (d.ρ i) (budget R i) →
    ∀ f : R.Row i → ℝ, (∀ v, f v ∈ Set.Icc (0:ℝ) 1) →
      Bulk.Cap (R.columnWeights l i) (Bulk.part τ (R.bias d.j d.t l i) f)
        (R.pwr i) (scale R l) (d.changedLevel l (R.pwr i)) := by
  filter_upwards [d.ready,R.matrix_input l] with i hi hp τ hτ f hf
  obtain ⟨w,hw,hx⟩ := d.bias_ratio i l
  exact Bulk.part_cap hp.tests (Averaging.joint_density hτ hi.restricted.2)
    (R.pwr_pos i) hf hw hx

def upperError (l : Bool) (n : ℕ) :=
  (rounds n:ℝ)*(blockError (1+1/R.c) n +
    forecastError (d.changedLevel l) (scale R l) n)

lemma upper_tiny (l : Bool) : Tiny (d.upperError l) := by
  have hp : 0 < scale R l := by
    obtain ⟨_,h⟩ := (d.base_cap l).exists
    exact h.pos
  have hc := R.hc
  have ht := (block_tiny (by positivity : 0 < 1+1/R.c)).add
    (forecast_tiny (d.changed_degree l) hp)
  apply ht.mul (B := 1)
  exact Eventually.of_forall fun n => by
    rw [abs_of_nonneg (Nat.cast_nonneg _),one_mul]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)


end DeletionWitness

end Subthree.Run
