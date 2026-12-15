import Subthree.WitnessVectors

/-! Section 36. Uniform projection and approximation estimates for a deletion witness. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def traceBound := d.width^2 + ((d.ξ^2)^2)⁻¹

lemma trace_pos : 0 < d.traceBound := by
  have := d.pos
  unfold traceBound
  positivity

lemma observation (hi : d.Ready i) :
    Op (analysis (d.σ i) (d.rowVec i)) (√(d.traceBound/√(R.pwr i:ℝ))) := by
  have ho : Op (analysis (d.σ i) (d.rowVec i))ᵀ
      (√((√(R.pwr i:ℝ)*(d.ξ^2)^2)⁻¹)) := by
    rw [rowVec,Bulk.dual]
    exact (d.w_variance hi).analysis_op (by positivity)
  have hh : Op _ _ := ho.transpose (Real.sqrt_nonneg _)
  rw [Matrix.transpose_transpose] at hh
  apply hh.weaken
  apply Real.sqrt_le_sqrt
  rw [_root_.mul_inv_rev,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (Real.sqrt_nonneg _)

def fluct (i : ℕ) (l : Bool) := Bulk.proj (d.rowVec i) (d.biasVec i l)

def allowance (l : Bool) := 1 + (topCoeff R l + d.traceBound * topCoeff R l)

theorem approximation (l : Bool) : ∀ᶠ i in U, 1 ≤ d.allowance l ∧
    ∃ z : R.Col i → Vec (R.Row i), Bulk.Approx (d.σ i) (R.columnWeights l i)
      (d.rowVec i) z (d.fluct i l) (R.pwr i) (eps (R.pwr i)) d.width (d.allowance l) := by
  filter_upwards [d.ready,d.top_bias l] with i hi h
  obtain ⟨hp,ht⟩ := h
  have hd := d.trace_pos
  exact ⟨le_add_of_nonneg_right (by positivity),
    Bulk.compress (Nat.cast_pos.mp (R.pwr_pos i)) hp.le hd
      (le_add_of_nonneg_right (by positivity)) (d.rowVec_bound i) (d.biasVec_bound i l)
      (d.observation hi) ht (le_add_of_nonneg_left zero_le_one)⟩


end DeletionWitness

end Subthree.Run
