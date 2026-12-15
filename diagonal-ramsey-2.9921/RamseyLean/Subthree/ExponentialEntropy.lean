import Subthree.ExponentialWeights

/-! Exact difference of relative entropies and uniqueness of the optimizer of a linear statistic with entropy penalty. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

lemma KL_expLaw (h : AC ρ μ) (f : V → ℝ) :
    KL ρ (expLaw μ f) = KL ρ μ - ρ.mean f + log (normalizer μ f) := by
  unfold KL
  rw [← ρ.mean_const (log (normalizer μ f)),← Weights.mean_sub,← Weights.mean_add]
  apply eq_mean
  intro i hi
  have hp := h i hi
  change log (ρ.mass i) - log (μ.mass i * exp (f i) / normalizer μ f) = _
  rw [Real.log_div (mul_pos hp (exp_pos _)).ne' (normalizer_pos _ _).ne',
    Real.log_mul hp.ne' (exp_pos _).ne',Real.log_exp]
  ring

lemma expLaw_attains (μ : Weights V) (f : V → ℝ) :
    (expLaw μ f).mean f - KL (expLaw μ f) μ = log (normalizer μ f) := by
  have h := KL_expLaw (expLaw_ac μ f) f
  rw [self] at h
  linarith only [h]

lemma expLaw_unique (h : AC ρ μ) (f : V → ℝ)
    (hm : ∀ σ : Weights V, AC σ μ → σ.mean f - KL σ μ ≤ ρ.mean f - KL ρ μ) :
    ρ = expLaw μ f := by
  apply KL_eq (ac_expLaw h f)
  rw [KL_expLaw h]
  have hu := hm _ (expLaw_ac μ f)
  rw [expLaw_attains] at hu
  linarith only [hu]

lemma expLaw_gap (hρ : ρ = expLaw μ f) (h : AC σ μ) :
    KL σ ρ = KL σ μ - KL ρ μ - (σ.mean f - ρ.mean f) := by
  subst ρ
  rw [KL_expLaw h,← expLaw_attains]
  ring


end Ent

end Subthree
