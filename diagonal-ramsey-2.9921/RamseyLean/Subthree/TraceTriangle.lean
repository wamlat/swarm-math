import Subthree.BandEntropy

/-! The trace norm triangle inequality for a signed correction through a reference test. -/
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

lemma nuclear_negative (A : Matrix I J ℝ) : nuclear (-A) ≤ nuclear A := by
  simpa only [abs_neg,abs_one,one_mul,neg_smul,one_smul] using nuclear_smul (-1) A

lemma nuclear_reverse (A B : Matrix I J ℝ) : nuclear (B-A) ≤ nuclear (A-B) := by
  simpa only [neg_sub] using nuclear_negative (A-B)

lemma nuclear_correction (H Q X Y : Matrix I J ℝ) (ha : 0 ≤ a) :
    nuclear (a • (H-Q)-Y) ≤ a * (nuclear (H-X)+nuclear (Q-X)) + nuclear Y := by
  rw [sub_eq_add_neg (a • _) Y]
  apply (nuclear_add _ _).trans
  apply add_le_add _ (nuclear_negative Y)
  apply (nuclear_smul a _).trans
  rw [abs_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [← sub_add_sub_cancel H X Q]
  exact (nuclear_add _ _).trans (add_le_add le_rfl (nuclear_reverse _ _))

lemma norm_le_nuclear (A : Matrix I J ℝ) : ‖A‖ ≤ nuclear A := by
  rcases (norm_nonneg A).eq_or_lt with hz|hp
  · exact hz.symm.trans_le (nuclear_nn _)
  have hu := (nuclear_dual A).2 ‖A‖ hp.le A (op_of_frob A)
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at hu
  exact le_of_mul_le_mul_left hu hp


end Residual

end Subthree.Frob
