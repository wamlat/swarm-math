import Subthree.WitnessEnvelopeBounds

/-! Convert two scalar mass estimates and a one-sided tail into the absolute mass error under the row weight. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Growth
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t n : ℝ}

open Sampling
variable {N k : ℕ} {j : Fin k → Fin N} {r : Fin k}
  {π₀ : Weights (Fin N → W)} {D B : ℝ}

lemma abs_mass {x z E r : ℝ} (hx : x ∈ Set.Icc (0:ℝ) E)
    (hz : z ≤ E) (hr : 0 ≤ r) :
    x*|z-1| ≤ x - x*z + (2*r)*x + 2*E^2 * hit (1+r < z) := by
  have hm := mul_nonneg hr hx.1
  have hn := hx.1.trans hx.2
  by_cases he : 1+r < z
  · rw [hit_one he,mul_one,abs_of_nonneg (by linarith only [he,hr] : 0 ≤ z-1)]
    have ht := (mul_le_mul_of_nonneg_left hz hx.1).trans (mul_le_mul_of_nonneg_right hx.2 hn)
    linarith only [ht,hx.1,hm]
  rw [hit_zero he,mul_zero,add_zero]
  have hu : |z-1| ≤ 1-z+2*r :=
    abs_le.mpr ⟨by linarith only [hr],by linarith only [le_of_not_gt he]⟩
  exact (mul_le_mul_of_nonneg_left hu hx.1).trans_eq (by ring)

theorem abs_mass_mean {x z : W → ℝ} {E r m : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) E) (hz : ∀ i, z i ≤ E) (hr : 0 ≤ r)
    (h₁ : |μ.mean x - m| ≤ a) (h₂ : |μ.mean (fun i => x i*z i) - m| ≤ b)
    (hm : μ.mean x ≤ 2) (he : μ.mean (fun i => hit (1+r < z i)) ≤ t) :
    μ.mean (fun i => x i*|z i-1|) ≤ a+b+4*r+2*(E^2*t) := by
  apply (μ.mean_mono fun i => abs_mass (hx i) (hz i) hr).trans
  rw [Weights.mean_add,Weights.mean_add,Weights.mean_sub,Weights.mean_scale,Weights.mean_scale]
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,mul_le_mul_of_nonneg_left hm hr,
    mul_le_mul_of_nonneg_left he (sq_nonneg E)]


end Growth

end Subthree
