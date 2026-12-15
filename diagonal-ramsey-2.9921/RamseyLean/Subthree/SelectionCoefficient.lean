import Subthree.SelectionScale

/-! Normalize the entropy penalty logarithmically so the change of density has a dimension-independent bound. -/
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

open Rates
variable {n : ℕ} {x y : ℝ}

def coefficient (C : ℝ) (n : ℕ) := 1 + log (C^2+1) + 6 * log n

lemma coeff_pos (C : ℝ) (n : ℕ) : 0 < coefficient C n := by
  have := Real.log_nonneg (show 1 ≤ C^2+1 from le_add_of_nonneg_left (sq_nonneg _))
  have := Rates.log_nn n
  unfold coefficient
  positivity

lemma coeff_slow (C : ℝ) : Slow (coefficient C) :=
  (Slow.constant _).add ((Slow.constant 6).mul slow_log)

lemma coeff_suffices (C : ℝ) (hn : 0 < n) :
    dphi ((n:ℝ)^6)⁻¹ (C^2) ≤ coefficient C n := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu : ((n:ℝ)^6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  have hv := Real.log_le_log (by positivity : 0 < C^2+((n:ℝ)^6)⁻¹)
    (add_le_add_right hu (C^2))
  rw [dphi,div_inv_eq_mul,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    coefficient]
  push_cast
  linarith only [hv]

theorem coeff_small (C : ℝ) : ∀ᶠ n in atTop,
    4*(C^2+1)*coefficient C n * eps n ^ 4 ≤ 1 :=
  (eps_rapid ((Slow.constant _).mul (coeff_slow C)) (by decide : 0 < 4)).zero.eventually
    (ge_mem_nhds zero_lt_one)


end Ent

end Subthree
