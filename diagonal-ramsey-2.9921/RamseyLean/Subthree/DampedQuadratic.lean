import Subthree.TrimmedTaylor

/-! Control the positive part of the damped quadratic by an admissible compression test. -/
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

lemma damped_majorant (hp : Q.PosSemidef) (τ : ℝ) :
    ∃ M : Matrix I I ℝ, M.PosSemidef ∧ (M - (τ^2 • Q - Q*Q)).PosSemidef ∧
      Op M (τ^4) ∧ M.trace ≤ τ^2*Q.trace := by
  classical
  obtain ⟨s,d,rfl⟩ := axes Q (positive_symm hp)
  have hn := hp.conjTranspose_mul_mul_same s.Q
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,s.diag,Matrix.posSemidef_diagonal_iff] at hn
  let f := fun i => max 0 (τ^2 * d i - d i * d i)
  refine ⟨s.mat f,Ent.Normal.axes_positive s (fun i => le_max_left _ _),?_,?_,?_⟩
  · rw [← s.smul,← s.mul,← s.sub,← s.sub]
    exact Ent.Normal.axes_positive s (fun i => sub_nonneg.mpr (le_max_right _ _))
  · apply s.operator (by positivity)
    intro i
    rw [abs_of_nonneg (le_max_left _ _ : 0 ≤ f i)]
    apply max_le (by positivity)
    nlinarith only [sq_nonneg (τ^2 - d i),sq_nonneg (τ^2)]
  rw [s.trace,s.trace,mul_sum]
  refine sum_le_sum (fun i _ => max_le (mul_nonneg (sq_nonneg _) (hn i)) ?_)
  exact sub_le_self _ (mul_self_nonneg _)


end Residual

end Subthree.Frob
