import Subthree.PietschDual

/-! Mix the optimizing Gram matrix with any rank-one test and take a square root. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Pietsch
open _root_.Matrix
variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
  {ν : Weights V} {μ σ : Weights W} {L : W → V → ℝ}
  {K B C D R t : ℝ} {z : V → Vec I} {x u : Vec I} {Z : Matrix I I ℝ}

lemma gram_mix (hz : ‖Z‖ ≤ 1) (hu : ‖u‖ ≤ 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ Y : Matrix I I ℝ, ‖Y‖ ≤ 1 ∧ ∀ x : Vec I,
      ‖Y*x‖^2 = (1-t)*‖Z*x‖^2 + t*⟪u,x⟫^2 := by
  have h₀ := sub_nonneg.mpr ht.2
  have hp : (u * uᵀ).PosSemidef := by
    simpa only [Matrix.transpose_transpose] using Localize.gram_pos uᵀ
  obtain ⟨Y⟩ := positive_root (((Localize.gram_pos Z).smul h₀).add (hp.smul ht.1))
  refine ⟨Y.S,le_of_sq_le_sq ?_ zero_le_one,fun x => ?_⟩
  · rw [← real_inner_self_eq_norm_sq,inner_trace,Y.gram,Matrix.trace_add,
      Matrix.trace_smul,Matrix.trace_smul,← inner_trace,← inner_trace',
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,smul_eq_mul,smul_eq_mul]
    have he := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) h₀)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) ht.1)
    exact he.trans_eq (by ring)
  have h : ⟪x,(u*uᵀ)*x⟫ = ⟪u,x⟫^2 := by
    rw [real_inner_comm,move_right,Quad.dyad_inner,pow_two]
  rw [← real_inner_self_eq_norm_sq,move_left,← Matrix.mul_assoc,Y.gram,
    Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,h,Matrix.mul_assoc,
    ← move_left,real_inner_self_eq_norm_sq]


end Pietsch

end Subthree
