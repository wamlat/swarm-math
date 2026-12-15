import Subthree.RunBlockMass

/-! Exact mass, entropy and a uniform linear approximation for restriction to one neighborhood. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
variable (j : Bool) (i : ℕ) (v : R.Row i)

def restricted (y : R.Col i) := R.block j i v y / R.blockMass j i v

lemma restricted_nn (y : R.Col i) : 0 ≤ R.restricted j i v y :=
  div_nonneg (R.block_range j i v y).1 (R.mass_pos j i v).le

lemma restricted_bound (y : R.Col i) : |R.restricted j i v y| ≤ 1/R.c := by
  rw [abs_of_nonneg (R.restricted_nn j i v y)]
  exact (div_le_div_of_nonneg_right (R.block_range j i v y).2 (R.mass_pos j i v).le).trans
    (div_le_div_of_nonneg_left zero_le_one R.hc (R.mass_lower j i v))

lemma restricted_mass : (R.columnWeights j i).mean (R.restricted j i v) = 1 := by
  unfold restricted
  simp only [div_eq_mul_inv,Weights.mean_right]
  exact mul_inv_cancel₀ (R.mass_pos j i v).ne'

lemma restricted_entropy :
    rowCost (R.columnWeights j i) (R.restricted j i v) = -log (R.blockMass j i v) := by
  have he (y : R.Col i) : Ent.xlog (R.restricted j i v y) =
      R.restricted j i v y * -log (R.blockMass j i v) := by
    rcases R.binary j i v y with h|h <;> simp [Ent.xlog,restricted,h,Real.log_inv]
  simp_rw [rowCost,he,Weights.mean_right,R.restricted_mass,one_mul]

lemma restricted_error (y : R.Col i) :
    |R.restricted j i v y - 1 - R.normalized j i v y| ≤ (1/R.c)*R.error i + R.error i := by
  have h : R.restricted j i v y * (R.blockMass j i v / R.den j i) =
      R.block j i v y / R.den j i := by
    have hp := R.mass_pos j i v
    unfold restricted
    field_simp
  have he : R.restricted j i v y - 1 - R.normalized j i v y =
      -(R.restricted j i v y * (R.blockMass j i v / R.den j i - 1)) -
      (R.normalized j i v y - (R.block j i v y / R.den j i - 1)) := by
    rw [mul_sub,h]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_mul]
  exact add_le_add (mul_le_mul (R.restricted_bound j i v y) (R.mass_error j i v)
    (abs_nonneg _) (one_div_pos.mpr R.hc).le) (R.block_error j i v y)

end Subthree.Run
