import Subthree.DampedQuadratic

/-! A fixed positive exponential moment for the damped form under the projection hypothesis. -/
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

variable {Q : Matrix I I ℝ} {τ q : ℝ}

lemma damped_form {M : Matrix I I ℝ} (hp : Q.PosSemidef)
    (hm : (M - (τ^2 • Q - Q*Q)).PosSemidef) (v : Vec I) :
    τ^2*⟪v,Q*v⟫ - ‖Q*v‖^2 ≤ ⟪v,M*v⟫ := by
  have he := positive_energy hm v
  rw [Matrix.sub_mul,inner_sub_right,sub_nonneg,Matrix.sub_mul,inner_sub_right,
    Matrix.smul_mul,real_inner_smul_right,Matrix.mul_assoc] at he
  rw [← real_inner_self_eq_norm_sq,move_left,positive_symm hp]
  exact he

lemma Projected.damped (h : Projected μ x n q) (hp : Q.PosSemidef)
    (ht : Q.trace ≤ τ^2*n) (hτ : 0 < τ) (hc : 0 ≤ c) (hr : c ≤ q/τ^4) :
    μ.mean (fun i => exp (c*(τ^2*⟪x i,Q*x i⟫ - ‖Q*x i‖^2))) ≤ exp 1 := by
  obtain ⟨M,hm,ho,hb,hs⟩ := damped_majorant hp τ
  have he : M.trace ≤ τ^4*n := by
    apply hs.trans
    exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq (by ring)
  apply le_trans _ (h.quadratic hm (by positivity) hb he)
  apply μ.mean_mono
  intro i
  rw [Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_left (damped_form hp ho _) hc).trans
    (mul_le_mul_of_nonneg_right hr (positive_energy hm _))


end Residual

end Subthree.Frob
