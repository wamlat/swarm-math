import Subthree.AverageRowRestriction

/-! The law of independent draws conditioned on the tuple test has uniformly bounded density and the required support. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

variable {u : (Fin k → W) → ℝ} {z : V → ℝ}

lemma draws_dominate (hh : ∀ w, ρ.mass w ≤ L * μ.mass w) (v : Fin k → W) :
    (draws k ρ).mass v ≤ L^k * (draws k μ).mass v := by
  simpa only [draws,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := univ) (fun i _ => ρ.nonneg (v i)) (fun i _ => hh (v i))

variable {τ : Weights (Fin k → W)}

lemma test_support (ht : Ent.DensityLaw (draws k ρ) τ u) (hu : 0 < (draws k ρ).mean u)
    (v : Fin k → W) (hv : 0 < τ.mass v) : 0 < u v := by
  have h := mul_pos hv hu
  rw [← ht.masses v] at h
  exact pos_of_mul_pos_right h ((draws k ρ).nonneg v)

lemma test_density (hh : ∀ w, ρ.mass w ≤ L * μ.mass w)
    (ht : Ent.DensityLaw (draws k ρ) τ u) (hu : ∀ v, u v ≤ 1)
    (hp : 0 < a) (hc : a ≤ (draws k ρ).mean u) :
    Ent.Density τ (draws k μ) (log (max 1 (L^k/a))) := by
  have hx : 1 ≤ max 1 (L^k/a) := le_max_left _ _
  refine ⟨Real.log_nonneg hx,?_⟩
  intro v
  rw [exp_log (zero_lt_one.trans_le hx)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ((draws k μ).nonneg v))
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  apply (mul_le_mul_of_nonneg_left hc (τ.nonneg v)).trans
  rw [← ht.masses v]
  exact (mul_le_of_le_one_right ((draws k ρ).nonneg v) (hu v)).trans (draws_dominate hh v)

end Averaging

end Subthree
