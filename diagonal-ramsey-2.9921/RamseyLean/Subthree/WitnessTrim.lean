import Subthree.BulkDiscard

/-! Trim a one-sided test to the two-sided central set. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def gainBound := d.ξ⁻¹ * (1+1/R.c)

lemma gain_bound (i : ℕ) (l : Bool) (u : R.Row i) (y : R.Col i) :
    |d.gain i l u y| ≤ d.gainBound := by
  apply (Pivot.mean_abs _ _).trans
  apply (d.ρ i).mean_le
  intro v
  rw [abs_mul,abs_of_nonneg (d.w_range i v u).1]
  exact mul_le_mul (d.w_range i v u).2 (d.bias_bound i l v y) (abs_nonneg _) (inv_pos.mpr d.pos).le

def central (i : ℕ) (l : Bool) (y : R.Col i) := -(eps (R.pwr i)^4) ≤ d.base i l y

def trim (i : ℕ) (l : Bool) (g : R.Col i → ℝ) (y : R.Col i) :=
  if d.base i l y ≤ eps (R.pwr i)^4 then g y else 0

lemma trim_bound {g : R.Col i → ℝ} (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ y, 0 < g y → d.central i l y) :
    d.Supported i l (d.trim i l g) ∧ ∀ y, d.trim i l g y ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · intro y hy
    unfold trim at hy
    split at hy
    · exact abs_le.mpr ⟨hs y hy,by assumption⟩
    exact (lt_irrefl _ hy).elim
  intro y
  unfold trim
  split
  · exact hg y
  exact ⟨le_rfl,zero_le_one⟩


end DeletionWitness

end Subthree.Run
