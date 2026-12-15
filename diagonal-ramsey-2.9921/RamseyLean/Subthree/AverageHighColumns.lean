import Subthree.AverageRectangle

/-! Separating columns above a chosen threshold and retaining the lower bound after a density change. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

open ES
variable [DecidableEq W] [DecidableEq V] {A : Finset V} {B : Finset W}

def high (B : Finset W) (f : W → ℝ) (a : ℝ) := B.filter fun w => a ≤ f w

omit [DecidableEq W] in
lemma truncate (μ : Weights W) (B : Finset W) (f : W → ℝ) (ha : 0 ≤ a) (hu : ∀ w, f w ≤ M) :
    ∑ w ∈ B, μ.mass w * f w ≤ a * mass μ B + M * mass μ (high B f a) := by
  rw [mass,mass,high,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  split
  · exact (mul_le_mul_of_nonneg_left (hu w) (μ.nonneg w)).trans
      ((mul_comm _ _).le.trans (le_add_of_nonneg_left (mul_nonneg ha (μ.nonneg w))))
  · next hn =>
    rw [mul_zero,add_zero,mul_comm a]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hn) (μ.nonneg w)

lemma cut_lower (hp : 0 < mass μ B) (hf : ∀ w ∈ B, a ≤ f w)
    (hρ : ∀ w, ρ.mass w ≤ b * (cutLaw μ B).mass w) : a ≤ ρ.mean f := by
  rw [← ρ.mean_const a]
  apply ρ.mean_except
  intro w hw
  apply hf
  by_contra h
  have he := cut_point μ B w
  simp only [ite_eq_right h,mul_zero] at he
  have ht := hρ w
  rw [(mul_eq_zero.mp he).resolve_right hp.ne',mul_zero] at ht
  exact hw.not_ge ht

end Averaging

end Subthree
