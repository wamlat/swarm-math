import Subthree.LinearSignal

/-! Trace norm bounds for changing either factor before a bounded right multiplication. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

lemma nuclear_post (A : Matrix I J ℝ) {B : Matrix J K ℝ} (hb : 0 ≤ b) (ho : Op B b) :
    nuclear (A*B) ≤ b*nuclear A := by
  apply nuclear_le
  intro Z hz
  rw [move_right]
  apply (le_abs_self _).trans
  apply (nuclear_dual A).2 b hb
  intro L _ X
  simpa only [one_mul] using Op.trans hz zero_le_one (ho.transpose hb) X

lemma nuclear_product (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    nuclear (A*B) ≤ ‖A‖*‖B‖ := by
  simpa only [Matrix.transpose_transpose,Matrix.frobenius_norm_transpose] using factor_nuclear A Bᵀ

lemma nuclear_two_terms (A B : Matrix I J ℝ) (X Y : Matrix J K ℝ) :
    nuclear (A*X-B*Y) ≤ ‖A-B‖*‖X‖ + ‖B‖*‖X-Y‖ := by
  have he : A*X-B*Y = (A-B)*X+B*(X-Y) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel]
  rw [he]
  exact (nuclear_add _ _).trans (add_le_add (nuclear_product _ _) (nuclear_product _ _))

lemma post_difference {Z : Matrix K L ℝ} (hz : Op Z b) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (A B : Matrix I J ℝ) (X Y : Matrix J K ℝ) :
    nuclear (n • (A*X)*Z - n • (B*Y)*Z) ≤
      b * (n * (‖A-B‖*‖X‖ + ‖B‖*‖X-Y‖)) := by
  rw [← Matrix.sub_mul,← smul_sub]
  apply (nuclear_post _ hb hz).trans
  apply mul_le_mul_of_nonneg_left _ hb
  apply (nuclear_smul _ _).trans
  rw [abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (nuclear_two_terms _ _ _ _) hn

end Residual

end Subthree.Frob
