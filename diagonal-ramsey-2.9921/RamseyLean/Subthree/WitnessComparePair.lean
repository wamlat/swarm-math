import Subthree.WitnessCompareOne

/-! Section 37. Every pair of distinct blocks has the Section 36 square as comparison, with uniform error. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def pairError (l : Bool) (n : ℕ) :=
  2 * (d.ξ⁻¹*(1/R.c)*d.error l n + d.error l n)

lemma pair_decay (l : Bool) : Rapid (d.pairError l) :=
  (((d.error_decay l).const _).add (d.error_decay l)).const _

theorem compare_pair (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      ∀ (f : R.Row i → ℝ) (g : R.Col i → ℝ), (∀ u, |f u| ≤ 1) → (∀ y, |g y| ≤ 1) →
      ∀ r t : Round R i, r ≠ t →
        |law.mean (fun v => d.evaluate i l f g (fun u y =>
          d.blockInc i l r v u y * d.blockInc i l t v u y)) -
          Bulk.score (d.σ i) (R.columnWeights l i) ((R.x i).entries l) f g (d.gain i l)| ≤
          d.pairError l (R.pwr i) := by
  filter_upwards [d.ready,d.tests l] with i hi ht law hl f g hf hg r t hrt
  have hs := ht.product (inv_pos.mpr d.pos) (one_div_pos.mpr R.hc)
    (fun x u => (abs_of_nonneg (d.w_range i x u).1).trans_le (d.w_range i x u).2)
    (fun x y => (abs_of_nonneg (d.H_range i l x y).1).trans_le (d.H_range i l x y).2)
    hf hg
  have h := Sampling.compare_two (T := d.increment i l) hl.process hrt hs (slots R i)
  have he := d.expected hi l (Sampling.weight ((R.x i).entries l) f g) (fun x => x^2)
  rw [he] at h
  rw [← d.square]
  exact h


end DeletionWitness

end Subthree.Run
