import Subthree.WitnessWeightedIncrement

/-! The uniform upper and lower increment estimates of Section 37 on good rows outside the joint exceptional event. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma weighted_limits (hi : d.Ready i) {v : Path R i} {u : R.Row i} {y : R.Col i}
    (hu : 0 < (d.σ i).mass u) (hg : d.Good i v u) (hs : d.Safe i l v u y)
    (r : Round R i) :
    d.blockBias i l r v y - 2*eps (R.pwr i)^2 ≤ d.mass i u*d.blockInc i l r v u y ∧
    d.mass i u*d.blockInc i l r v u y ≤ 2*eps (R.pwr i)^2 := by
  rw [d.weighted_increment hi l r v u hu,d.split_portion i l r v u y]
  obtain ⟨ha,hb⟩ := abs_le.mp (d.mass_error i hg r)
  exact ⟨by linarith only [ha,hs.2 r],by linarith only [hb,hs.1 r]⟩

lemma unweight {x M C : ℝ} (hm : d.ξ ≤ M) (hc : 0 ≤ C) (h : M*x ≤ C) :
    x ≤ C/d.ξ := by
  apply le_of_mul_le_mul_left _ (d.pos.trans_le hm)
  exact h.trans ((div_mul_cancel₀ C d.pos.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left hm (div_nonneg hc d.pos.le)) |>.trans_eq (mul_comm _ _))

theorem increment_cap (hi : d.Ready i) {v : Path R i} {u : R.Row i} {y : R.Col i}
    (hu : 0 < (d.σ i).mass u) (hg : d.Good i v u) (hs : d.Safe i l v u y)
    (r : Round R i) :
    -1 ≤ d.blockInc i l r v u y ∧ d.blockInc i l r v u y ≤ 2*eps (R.pwr i)^2/d.ξ ∧
    d.blockBias i l r v y - 2*eps (R.pwr i)^2 ≤ d.mass i u*d.blockInc i l r v u y := by
  obtain ⟨ha,hb⟩ := d.weighted_limits hi hu hg hs r
  exact ⟨by linarith only [(d.increment_range i l r v u y).1],
    d.unweight (d.high hi u hu) (by positivity) hb,ha⟩


end DeletionWitness

end Subthree.Run
