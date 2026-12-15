import Subthree.GrowthCharge

/-! The penalty exponent times any slowly growing term is eventually at most one. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling

def Active (R : Run P) (l : Bool) := Pivot.Penalty (R.columnWeights l) R.pwr
  (R.exponentR l) (R.exponentX l) (weightPrice s l)


lemma exponent_small (h : Pivot.Penalty (R.columnWeights l) R.pwr
    (R.exponentR l) (R.exponentX l) (weightPrice s l)) {f : ℕ → ℝ} (hf : Slow f) :
    ∀ᶠ i in U, R.exponentX l i * f (R.pwr i) ≤ 1 := by
  have ht := (((Slow.constant (weightPrice s l)).mul hf).add
    (Slow.constant (weightPrice s l))).div_nat.zero.comp R.pwr_limit
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with i hi
  change (weightPrice s l * f (R.pwr i) + weightPrice s l)/(R.pwr i:ℝ) ≤ 1 at hi
  have he := (div_le_iff₀ (R.pwr_pos i)).mp hi
  apply le_of_mul_le_mul_left _ (h.pos i)
  rw [← mul_assoc,h.rate]
  linarith only [he,h.scale i,h.rate i]

lemma active_or_zero (R : Run P) (l : Bool) :
    Active R l ∨ (weightPrice s l = 0 ∧ ∀ i, R.exponentR l i = 0) := by
  cases l
  · rcases s.hu.eq_or_lt with he|hp
    · exact .inr ⟨by simp [weightPrice,← he], fun i => (R.x i).K.bzero.mpr he.symm⟩
    exact .inl (R.blue_penalty hp)
  exact .inl R.red_penalty


end DeletionWitness

end Subthree.Run
