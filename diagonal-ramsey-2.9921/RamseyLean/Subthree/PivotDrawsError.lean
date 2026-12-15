import Subthree.RunFactorMatches

/-! Mean-square error after substituting each summand in a fixed independent tuple. -/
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

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

open Observe
variable {m k : ℕ}

lemma draws_error (μ : Weights W) (ν : Weights V) (F S : V → W → ℝ)
    (T : (Fin k → W) → V → ℝ) :
    (draws k μ).mean (fun a => ν.mean fun w => (T a w - ∑ l, S w (a l))^2) ≤
      2 * (draws k μ).mean (fun a => ν.mean fun w => (T a w - ∑ l, F w (a l))^2) +
      2 * (k * (k * μ.mean (fun v => ν.mean fun w => (F w v - S w v)^2))) := by
  let f := fun v => ν.mean fun w => (F w v - S w v)^2
  rw [← Coupling.draws_sum μ k f,← Weights.mean_scale,← Weights.mean_scale,
    ← Weights.mean_scale,← Weights.mean_add]
  apply Weights.mean_mono
  intro a
  rw [Flat.sum_mean ν (fun w l => (F w (a l) - S w (a l))^2),
    ← Weights.mean_scale,← Weights.mean_scale,← Weights.mean_scale,← Weights.mean_add]
  apply Weights.mean_mono
  intro w
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin k => (1:ℝ)) (fun l => F w (a l) - S w (a l))
  simp only [one_mul,one_pow,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hh
  nlinarith only [hh,sq_nonneg (T a w - (∑ l, F w (a l)) -
    ((∑ l, F w (a l)) - ∑ l, S w (a l)))]

end Pivot

end Residual

end Subthree.Frob
