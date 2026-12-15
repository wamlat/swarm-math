import Subthree.RunBlocks

/-! The mass of every retained neighborhood is uniformly positive and close to the column density. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
variable (j : Bool) (i : ℕ) (v : R.Row i)

lemma mass_lower : R.c ≤ R.blockMass j i v := by
  let x := R.x i
  obtain ⟨l,rfl⟩ := x.rows.surjective v
  cases j
  · have hl : R.c ≤ x.blue.β := (R.shifts i).symm.trans_le x.witness.right
    have ha := x.right l
    unfold Overlaps.Cert.Arm.Δ Weights.excess at ha
    change R.c ≤ x.blue.ν.mean (x.blue.H (x.label l))
    linarith only [ha,hl,x.blue.hp]
  have hl : R.c ≤ x.red.β := (R.shifts i).symm.trans_le x.witness.left
  have ha := x.left l
  unfold Overlaps.Cert.Arm.Δ Weights.excess at ha
  change R.c ≤ x.red.ν.mean (x.red.H (x.label l))
  linarith only [ha,hl,x.red.hp]

lemma mass_pos : 0 < R.blockMass j i v := R.hc.trans_le (R.mass_lower j i v)

lemma block_error (y : R.Col i) :
    |R.normalized j i v y - (R.block j i v y / R.den j i - 1)| ≤ R.error i := by
  obtain ⟨l,rfl⟩ := (R.x i).rows.surjective v
  cases j
  · exact R.uniform_blue i l y
  · exact R.uniform_red i l y

lemma mass_error : |R.blockMass j i v / R.den j i - 1| ≤ R.error i := by
  have h := (mean_abs (R.columnWeights j i) _).trans
    ((R.columnWeights j i).mean_le (R.block_error j i v))
  simp only [normalized,div_eq_mul_inv,Weights.mean_sub,Weights.mean_right,Weights.mean_const,
    R.graph_centred,zero_mul,zero_sub,abs_neg] at h
  exact h

lemma error_nn : 0 ≤ R.error i := div_nonneg (R.x i).tolerance_pos.le R.hc.le

lemma mass_close : |R.blockMass j i v - R.den j i| ≤ R.error i := by
  have hd := R.den_pos j i
  rw [show R.blockMass j i v - R.den j i =
    (R.blockMass j i v / R.den j i - 1) * R.den j i by field_simp,
    abs_mul,abs_of_pos hd]
  exact (mul_le_of_le_one_right (abs_nonneg _) (R.den_bounds j i).2).trans (R.mass_error j i v)

end Subthree.Run
