import Subthree.WitnessIncrementCap

/-! On the central columns, good weight and column tests give a two-sided factor estimate. On the other columns retain the signed lower bound. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma coarse_lower (hi : d.Ready i) {v : Path R i} {u : R.Row i} {y : R.Col i}
    (hu : 0 < (d.σ i).mass u) (hg : d.Good i v u) (hs : d.Safe i l v u y)
    (hy : d.GoodColumn i l v y) (r : Round R i) :
    d.base i l y - 3*eps (R.pwr i)^2 ≤ d.mass i u*d.blockInc i l r v u y := by
  have h := (abs_le.mp (hy r)).1
  linarith only [h,(d.weighted_limits hi hu hg hs r).1]

lemma small_increment (hi : d.Ready i) {v : Path R i} {u : R.Row i} {y : R.Col i}
    (hu : 0 < (d.σ i).mass u) (hg : d.Good i v u) (hs : d.Safe i l v u y)
    (hy : d.GoodColumn i l v y) (hc : d.central i l y) (r : Round R i) :
    |d.blockInc i l r v u y| ≤ 4*eps (R.pwr i)^2/d.ξ := by
  have hn := Nat.cast_pos.mp (R.pwr_pos i)
  have he := pow_le_pow_of_le_one (eps_pos hn).le (eps_le hn) (by decide : 2 ≤ 4)
  apply d.unweight (d.high hi u hu) (by positivity)
  rw [← abs_of_nonneg (d.mass_range i u).1,← abs_mul,abs_le]
  unfold central at hc
  exact ⟨by linarith only [he,hc,d.coarse_lower hi hu hg hs hy r],
    by linarith only [(d.weighted_limits hi hu hg hs r).2,sq_nonneg (eps (R.pwr i))]⟩


end DeletionWitness

end Subthree.Run
