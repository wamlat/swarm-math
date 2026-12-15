import Subthree.WitnessOperator

/-! One entropy-bounded replacement against the graph kernel, uniformly in the product multipliers. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def error (l : Bool) (n : ℕ) := d.price l n * eps n ^ 20 / d.ξ^2

lemma error_decay (l : Bool) : Rapid (d.error l) := by
  unfold error
  simp only [div_eq_mul_inv]
  exact (eps_rapid (d.price_slow l) (by decide : 0 < 20)).right _

def test (i : ℕ) (l : Bool) (f : R.Row i → ℝ) (g : R.Col i → ℝ) :=
  probe (d.σ i) (R.columnWeights l i) ((R.x i).entries l) (d.w i) (d.H i l) f g

theorem replace_one (l : Bool) :
    ∀ᶠ i in U, ∀ τ, d.Nearby i τ →
      ∀ (f : R.Row i → ℝ) (g : R.Col i → ℝ), (∀ u, |f u| ≤ 1) → (∀ y, |g y| ≤ 1) →
        |τ.mean (d.test i l f g) - (d.ρ i).mean (d.test i l f g)| ≤ d.error l (R.pwr i) := by
  filter_upwards [d.ready,d.sizes l] with i hi hs τ ht f g hf hg
  exact probe_change (d.sees_w hi) (d.sees_H i l) (d.regular hi) ht (sq_pos_of_pos d.pos)
    (d.control hi l).2 hs hf hg


end DeletionWitness

end Subthree.Run
