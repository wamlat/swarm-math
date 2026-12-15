import Subthree.SamplingDeviation

/-! The same pointwise square estimate works for every subset of the rounds. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def wave (i : ℕ) (l : Bool) (S : Finset (Round R i)) (v : Path R i)
    (u : R.Row i) (y : R.Col i) :=
  hit (d.Good i v u) * d.productOn i l v u y S - 1

def largeProduct (n : ℕ) := exp (d.blockLimit * rounds n) + 1

lemma wave_sq (hi : d.Ready i) (hn : d.Narrow (R.pwr i)) (l : Bool)
    (S : Finset (Round R i)) (v : Path R i) (u : R.Row i) (hu : 0 < (d.σ i).mass u)
    (y : R.Col i) :
    (d.wave i l S v u y)^2 ≤
      d.smallProduct (R.pwr i)^2 + hit (¬ d.Good i v u) +
      (exp 1+1)^2 * (hit (¬ d.central i l y) + hit (¬ d.GoodColumn i l v y)) +
      d.largeProduct (R.pwr i)^2 * hit (¬ d.Safe i l v u y) := by
  have hk := (card_le_univ S).trans_eq (Fintype.card_fin _)
  apply Sampling.deviation
  · apply (abs_sub _ _).trans
    rw [abs_one]
    exact add_le_add (Expansion.full_exp hk d.blockLimit_pos.le
      (fun r => d.increment_range i l r v u y)) le_rfl
  · intro hg hs
    have hx (r : Round R i) : -1 ≤ d.increments i l v u y r ∧
        d.increments i l v u y r ≤ d.radius (R.pwr i) := by
      have ht := d.increment_cap hi hu hg hs r
      exact ⟨ht.1,ht.2.1.trans (d.radius_bounds _).2.1⟩
    have hp := Expansion.full_le hk hn.1.1 hn.2 hx
    apply (abs_sub _ _).trans
    exact add_le_add ((abs_of_nonneg hp.1).trans_le hp.2) abs_one.le
  intro hg hs hc hy
  exact Expansion.product_error hk hn.1 hn.2 fun r =>
    (d.small_increment hi hu hg hs hy hc r).trans_eq (d.radius_bounds _).2.2


end DeletionWitness

end Subthree.Run
