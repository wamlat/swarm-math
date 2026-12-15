import Subthree.WitnessRatio

/-! The selected pivot density costs O(√n). The top n directions of either neighborhood map have energy O(1 / √n). -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def densityScale (R : Run P) := 6*(lengthBound (1/R.c))^2 + 1

lemma density_budget : ∀ᶠ i in U, R.chosenRate d.ξ d.exponent (R.pwr i) + exp 1 ≤
    densityScale R * √(R.pwr i:ℝ) := by
  have hs := ((R.selectCost_slow d.ξ).add (slow_restriction d.exponent)).add
    (Slow.constant (exp 1))
  have ht := hs (1/2) (by norm_num)
  filter_upwards [R.pwr_limit.eventually (ht.eventually (gt_mem_nhds zero_lt_one))]
    with i hi
  rw [← Real.sqrt_eq_rpow,div_lt_iff₀ (Real.sqrt_pos.mpr (R.pwr_pos i)),one_mul] at hi
  unfold chosenRate pivotBudget regularCost densityScale
  linarith only [hi]

def topCoeff (R : Run P) (l : Bool) :=
  densityScale R / Signs.exponent (Signs.graphCost (s.price l) R.δ R.c)

def biasVec (i : ℕ) (l : Bool) :=
  Bulk.columns (d.ρ i) (R.bias d.j d.t l i)

lemma top_bias (l : Bool) : ∀ᶠ i in U, 0 < topCoeff R l ∧
    Retain.Top (analysis (R.columnWeights l i) (d.biasVec i l))ᵀ (R.pwr i)
      (topCoeff R l / √(R.pwr i:ℝ)) := by
  filter_upwards [d.ready,R.matrix_input l,d.density_budget] with i hi ht hb
  have hs := (Signs.projections ht le_rfl).1
  obtain ⟨f,hf,hx⟩ := d.bias_ratio i l
  exact ⟨div_pos (by unfold densityScale; positivity) (Signs.exponent_pos hs.pos),
    Bulk.bias_top hs (R.pwr_pos i) hi.restricted.2 hb hf hx⟩


end DeletionWitness

end Subthree.Run
