import Subthree.PositiveComparison

/-! A spectral cutoff with a squared codimension estimate from the Frobenius norm. -/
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

variable [DecidableEq I]

theorem small_projection {M : Matrix I I ℝ} (hs : Mᵀ = M) (ha : 0 ≤ a) :
    ∃ F : Matrix I I ℝ, IsProj F ∧ Op (F*M*F) a ∧ a^2*‖1-F‖^2 ≤ ‖M‖^2 := by
  obtain ⟨q,e,rfl⟩ := axes M hs
  let f (i : I) := if |e i| ≤ a then (1:ℝ) else 0
  refine ⟨q.mat f,⟨q.symm f,?_⟩,?_,?_⟩
  · rw [← q.mul]
    congr 1
    funext i
    unfold f
    split <;> simp
  · rw [← q.mul,← q.mul]
    apply q.operator ha
    intro i
    unfold f
    split
    · simpa only [one_mul,mul_one] using (by assumption : |e i| ≤ a)
    simpa using ha
  rw [← q.one,← q.sub,q.norm_sq,q.norm_sq,mul_sum]
  apply sum_le_sum
  intro i _
  unfold f
  split
  · simpa using sq_nonneg (e i)
  next h =>
    rw [sub_zero,one_pow,mul_one,← sq_abs (e i)]
    exact pow_le_pow_left₀ ha (not_le.mp h).le _


end Residual

end Subthree.Frob
