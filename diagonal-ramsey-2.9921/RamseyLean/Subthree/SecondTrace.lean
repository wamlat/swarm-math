import Subthree.UnitOrder

/-! Trace norm bound on the squared block covariance evaluated at each row. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

lemma p₂_encode (n : ℝ) (F : Matrix I I ℝ) (ν : Weights V) (v : V → Vec I) :
    encode μ ν (fun w y => D.p₂ n F w (v y)) =
      (encode ν μ (fun y w => ‖applyAll (units (D.scaled n F)) (x w) * liftTwo v y‖^2))ᵀ := by
  ext w y
  simp only [Matrix.transpose_apply,encode,Matrix.of_apply,liftTwo,units_action,
    mul_comm (√(ν.mass y)) (√(μ.mass w))]
  rfl

theorem second_nuclear (h : D.Cut n t F) (hp : Prior μ x n d b a C)
    (ν : Weights V) (v : V → Vec I) :
    nuclear (encode μ ν (fun w y => D.p₂ n F w (v y))) ≤
      b*n*‖encode μ μ D.N‖ * √(√(gramMoment ν v 8) * √(gramMoment μ x 4)) := by
  rw [D.p₂_encode]
  apply (nuclear_transpose _).trans
  apply (energy_trace ν μ (liftTwo v) x _).trans
  have he : gramMoment ν (liftTwo v) 4 = gramMoment ν v 8 := by
    simp only [gramMoment,lift_kernel,← pow_mul]
  rw [he]
  exact mul_le_mul_of_nonneg_right (D.unit_bound h hp) (Real.sqrt_nonneg _)


end Band

end Residual

end Subthree.Frob
