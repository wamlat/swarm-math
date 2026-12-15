import Subthree.WeightedProduct

/-! A matrix Cauchy–Schwarz estimate at the half and three-half powers of a positive matrix. -/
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

variable {M X : Matrix I I ℝ}

lemma trace_schwarz (hm : M.PosSemidef) (A B : Matrix I J ℝ) :
    ⟪M,A*Bᵀ⟫^2 ≤ ⟪M,A*Aᵀ⟫ * ⟪M,B*Bᵀ⟫ := by
  obtain ⟨w⟩ := positive_root hm
  have he (Y Z : Matrix I J ℝ) : ⟪M,Y*Zᵀ⟫ = ⟪w.S*Y,w.S*Z⟫ := by
    simpa only [Matrix.transpose_transpose,w.gram] using swap_pair w.Sᵀ w.Sᵀ Y Z
  rw [he,he,he,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← mul_pow,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

lemma trace_half_powers (hm : M.PosSemidef) (u : PositiveRoot X) :
    ⟪M,X⟫^2 ≤ ⟪M,u.S⟫ * ⟪M,u.S*X⟫ := by
  obtain ⟨z⟩ := positive_root u.pos
  have he := trace_schwarz hm z.S (u.S*z.S)
  rw [Matrix.transpose_mul,u.symm,z.symm,← Matrix.mul_assoc z.S,z.square,u.square,
    Matrix.mul_assoc u.S z.S,← Matrix.mul_assoc z.S,z.square,u.square] at he
  exact he

end Residual

end Subthree.Frob
