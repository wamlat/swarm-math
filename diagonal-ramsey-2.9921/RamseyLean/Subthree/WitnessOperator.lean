import Subthree.WitnessSingle

/-! One explicit subpolynomial price for the reweighted column operator after the high rows have been selected. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def price (l : Bool) (n : ℕ) :=
  1 + √(exp (log d.ξ⁻¹)) * R.colPrice d.exponent l n

lemma price_slow (l : Bool) : Slow (d.price l) :=
  (Slow.constant 1).add ((Slow.constant _).mul (R.colPrice_slow _ _))

lemma control (h : d.Ready i) (l : Bool) :
    1 ≤ d.price l (R.pwr i) ∧
    Pietsch.Control (d.σ i) (R.columnWeights l i) (d.γ i l) ((R.x i).entries l)
      (d.price l (R.pwr i)) := by
  have hc := (h.columns l).change h.rows.1
  have hp := hc.pos
  refine ⟨le_add_of_nonneg_right hp.le,add_pos zero_lt_one hp,hc.ac,hc.half,fun f => ?_⟩
  exact (hc.test f).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le (le_add_of_nonneg_left zero_le_one) _) (Weighted.energy_nn _ _))

def mat (i : ℕ) (l : Bool) :=
  encode (d.σ i) (d.γ i l)
    (Pietsch.kernel (R.columnWeights l i) (d.γ i l) ((R.x i).entries l))

theorem sizes (l : Bool) : ∀ᶠ i in U, ‖d.mat i l‖ ≤ d.price l (R.pwr i)*(R.pwr i:ℝ)^3 := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp R.pwr_limit
  filter_upwards [d.ready,R.matrix_input l,ht.eventually (eventually_ge_atTop (2*(2/R.c))),
    ht.eventually (eventually_ge_atTop 1)] with i hi hL hn hu
  change 2*(2/R.c) ≤ (R.pwr i:ℝ) at hn
  change 1 ≤ (R.pwr i:ℝ) at hu
  obtain ⟨ha,hb⟩ := d.control hi l
  have hc := R.hc
  apply (hb.hs (by positivity) hL.size).trans
  rw [← mul_assoc]
  apply le_trans _ (le_mul_of_one_le_left (by positivity) ha)
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans
    (by rw [← pow_two]; exact pow_le_pow_right₀ hu (by decide))


end DeletionWitness

end Subthree.Run
