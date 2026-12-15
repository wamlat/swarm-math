import Subthree.SelectionExponent

/-! Section 35. Select a single pivot law for all quadratic tests, uniformly over finite index sets. -/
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

structure RegularLaw (ρ : Weights V) (z : V → Vec I) (n : ℕ) : Prop where
  stable : MeanStable ρ z (√(n:ℝ))
  variance : Variance ρ (fun v => z v - meanVec ρ z) (√(n:ℝ))⁻¹
  test : ∀ σ, AC σ ρ → KL σ ρ ≤ (eps n ^ 6)⁻¹ →
    ∀ A : Matrix I I ℝ, Op A 1 → ‖A‖ ≤ (n:ℝ)^3 →
      |σ.mean (fun v => ⟪z v,A*z v⟫) - ρ.mean (fun v => ⟪z v,A*z v⟫)| ≤ eps n ^ 20

theorem select_regular (C : ℝ) : ∀ᶠ n : ℕ in atTop,
    ∀ {V I : Type} [Fintype V] [Fintype I] (θ : Weights V) (z : V → Vec I),
      (∀ v, ‖z v‖ ≤ C) →
        ∃ ρ, Density ρ θ (√(n:ℝ)*(6*C^2)) ∧ RegularLaw ρ z n := by
  filter_upwards [eventually_gt_atTop (0:ℕ),coeff_small C] with n hn he
  intro V I _ _ θ z hz
  obtain ⟨ρ,d,m,v,h⟩ := simultaneous θ hz (by positivity : 0 < √(n:ℝ))
    (by positivity) (coeff_pos C n) (coeff_suffices C hn)
  refine ⟨ρ,d,m,v,fun σ hσ hd A ho hA => ?_⟩
  exact selection_exponent hn he (nonneg hσ) (norm_nonneg A) hA hd (h σ hσ A ho)


end Ent

end Subthree
