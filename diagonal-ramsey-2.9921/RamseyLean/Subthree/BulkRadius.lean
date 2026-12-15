import Subthree.BulkDistance

/-! Choose the smoothing radius separately for each column and normalize the two vectors in the phase. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

def radius (e : ℝ) (q : V → Vec I) (y : V) := e^2*(‖q y‖^2+e^2)

def direction (e : ℝ) (q : V → Vec I) (y : V) :=
  (√(radius e q y))⁻¹ • (e • q y)

omit [Fintype V] in
lemma radius_pos (he : 0 < e) (q : V → Vec I) (y : V) : 0 < radius e q y := by
  unfold radius
  positivity

omit [Fintype V] in
lemma radius_lower (e : ℝ) (q : V → Vec I) (y : V) : e^4 ≤ radius e q y := by
  rw [show e^4 = e^2*e^2 by ring,radius]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)

omit [Fintype V] in
lemma direction_le (he : 0 < e) (q : V → Vec I) (y : V) : ‖direction e q y‖ ≤ 1 := by
  have hp := radius_pos he q y
  rw [direction,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he,
    abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,radius]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

omit [Fintype V] in
lemma direction_test (he : 0 < e) (x : Vec I) (q : V → Vec I) (y : V) :
    ⟪e⁻¹ • x,direction e q y⟫ = ⟪x,q y⟫ / √(radius e q y) := by
  rw [direction,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    mul_left_comm,inv_mul_cancel_left₀ he.ne',div_eq_inv_mul]


end Bulk

end Subthree
