import Subthree.WitnessCut

/-! Uniform comparison before and after restricting to good rows. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def rowError (l : Bool) (j n : ℕ) := d.multCost l j n * √(eps n^30)

lemma rowError_decay (l : Bool) (j : ℕ) : Rapid (d.rowError l j) := by
  have hp : Slow (d.multCost l j) := (Slow.constant _).mul (d.price_slow l)
  have ht : ∀ n, √(eps n ^ 30) = eps n ^ 15 := by
    intro n
    have ha : 0 ≤ eps n := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [show (30:ℕ) = 15*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
  unfold rowError
  simp only [ht]
  exact ((eps_degree 15).left hp).rapid (by norm_num)

lemma exclude_rows (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ g, Pattern.UnitTest g → ∀ j (X : Path R i → R.Row i → R.Col i → ℝ),
      (∀ v, d.Controls i l j (X v)) →
      law.mean (fun v => d.evaluate i l (d.mass i) g (X v)) -
        law.mean (fun v => d.evaluate i l (d.goodMass i v) g (X v)) ≤
        d.rowError l j (R.pwr i) := by
  filter_upwards [d.ready,d.good_rows] with i hi he law hl g hg j X hX
  exact Cut.exclude (T := X) (P := d.Good i) (L := (R.x i).entries l) hX
    (d.multCost_pos hi l j).le (d.mass_range i) hg (he law hl)

lemma controls_linear (hi : d.Ready i) (l : Bool) (r : Round R i) (v : Path R i) :
    d.Controls i l 1 (d.blockInc i l r v) := by
  intro p f g a b hp ha hb hf hg
  simpa only [mul_one] using d.controls_more l (d.controls_one hi l) r v hp ha hb hf hg


end DeletionWitness

end Subthree.Run
