import Subthree.KernelConversion

/-! The split holds on the original vertices, with equality and
positive semidefiniteness at every index. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

lemma row_live (i : ℕ) (x : R.Row i) : 0 < (R.rowWeights i).mass x :=
  div_pos x.property.1 ((by norm_num : (0:ℝ) < 1/2).trans_le (R.x i).half)

def kernel (D : RowOp R.Row R.pwr) (i : ℕ) : R.Row i → R.Row i → ℝ :=
  decode (R.rowWeights i) (R.rowWeights i) (D.rep.val i)

lemma kernel_encode (D : RowOp R.Row R.pwr) (i : ℕ) :
    encode (R.rowWeights i) (R.rowWeights i) (R.kernel D i) = D.rep.val i :=
  encode_decode (R.row_live i) (R.row_live i) _

lemma kernel_pos {D : RowOp R.Row R.pwr} (hd : D.Positive) (i : ℕ) :
    (_root_.Matrix.of (R.kernel D i)).PosSemidef :=
  decode_pos _ ((hd i).smul (by positivity : 0 ≤ (R.pwr i:ℝ)⁻¹))

lemma kernel_overlap (j : Bool) (i : ℕ) :
    R.kernel (R.overlap j) i = (R.x i).X j := by
  rw [kernel,overlap_rep,decode_encode (R.row_live i) (R.row_live i)]

theorem kernel_sum (E : Projector R.Row) (j : Bool) (i : ℕ) (x y : R.Row i) :
    R.kernel (R.part E j) i x y + R.kernel (R.part E.complement j) i x y =
      (R.x i).X j x y := by
  have he : (R.part E j).rep.val i + (R.part E.complement j).rep.val i =
      (R.overlap j).rep.val i := by
    change (R.pwr i:ℝ)⁻¹ • (R.part E j).T i + (R.pwr i:ℝ)⁻¹ • (R.part E.complement j).T i =
      (R.pwr i:ℝ)⁻¹ • (R.overlap j).T i
    rw [← smul_add,part_sum,overlap_formula]
  rw [← R.kernel_overlap j i,kernel,kernel,kernel,← he,decode_add]

end Subthree.Run
