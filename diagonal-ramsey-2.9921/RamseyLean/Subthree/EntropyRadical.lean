import Subthree.EntropyRootTest

/-! Control a quadratic statistic by factoring the difference of second moments in the correct order. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

open Frob Tensor Residual
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] {z : V → Vec I} {C : ℝ}

open _root_.Matrix Quad
variable [DecidableEq I] {a b x y k : ℝ} {A P Q : Matrix I I ℝ}

theorem rad_test (D : MomentAxes σ z) (E : MomentAxes ρ z)
    (ha : 0 ≤ a) (hz : ∀ v, ‖z v‖ ≤ C) (ho : Op A 1) :
    (σ.mean (fun i => ⟪z i,A*z i⟫) - ρ.mean (fun i => ⟪z i,A*z i⟫))^2 ≤
      4*(C^2+a*‖A‖^2)*‖D.rad a-E.rad a‖^2 := by
  have he : momentMatrix σ z - momentMatrix ρ z =
      D.rad a * (D.rad a - E.rad a) + (D.rad a - E.rad a) * E.rad a := by
    rw [Matrix.mul_sub,Matrix.sub_mul,D.rad_sq ha,E.rad_sq ha]
    abel
  rw [← moment_test, ← moment_test,← inner_sub_left,he,inner_add_left,
    move_left,move_right (D.rad a - _)]
  have h : ‖D.rad a-E.rad a‖ * (‖(D.rad a)ᵀ * A‖ + ‖A * (E.rad a)ᵀ‖) ≤
      ‖D.rad a-E.rad a‖ * (2 * √(C^2+a*‖A‖^2)) := by
    rw [two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (D.test_left ha hz ho)
      (E.test_right ha hz ho)) (norm_nonneg _)
  rw [mul_add] at h
  have hh := (abs_add_le _ _).trans ((add_le_add
    (abs_real_inner_le_norm (D.rad a - E.rad a) ((D.rad a)ᵀ * A))
    (abs_real_inner_le_norm (D.rad a - E.rad a) (A * (E.rad a)ᵀ))).trans h)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq (by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring)


end Ent

end Subthree
