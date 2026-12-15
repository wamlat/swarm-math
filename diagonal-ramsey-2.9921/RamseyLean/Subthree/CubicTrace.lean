import Subthree.TraceHalfPowers

/-! Cubic interpolation between the first and second powers of a positive kernel. -/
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

lemma trace_second (hm : M.PosSemidef) (hx : X.PosSemidef) :
    0 ≤ ⟪M,X*X⟫ := by
  rw [real_inner_comm,move_right,positive_symm hx]
  exact positive_energy hm X

theorem cubic_trace (hm : M.PosSemidef) (hx : X.PosSemidef) :
    ⟪M,X⟫^3 ≤ ‖M‖^2 * X.trace * ⟪M,X*X⟫ := by
  obtain ⟨u⟩ := positive_root hx
  have hp := Ent.Normal.positive_pair hm hx
  have hh := trace_second hm hx
  rcases hp.eq_or_lt with hz|ht
  · rw [← hz,zero_pow (by decide : (3:ℕ) ≠ 0)]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hx.trace_nonneg) hh
  have hs : ⟪M,u.S⟫^2 ≤ ‖M‖^2 * X.trace := by
    have he := pow_le_pow_left₀ (Ent.Normal.positive_pair hm u.pos) (inner_le _ _) 2
    rwa [mul_pow,← gram_columns u.S,u.gram] at he
  have he := trace_schwarz hm u.S X
  rw [positive_symm hx,u.symm,u.square] at he
  have hg := pow_le_pow_left₀ (sq_nonneg _) (trace_half_powers hm u) 2
  rw [mul_pow] at hg
  apply le_of_mul_le_mul_right _ ht
  calc
    _ = (⟪M,X⟫^2)^2 := by ring
    _ ≤ _ := hg
    _ ≤ _ := mul_le_mul hs he (sq_nonneg _) (mul_nonneg (sq_nonneg _) hx.trace_nonneg)
    _ = _ := by ring


end Residual

end Subthree.Frob
