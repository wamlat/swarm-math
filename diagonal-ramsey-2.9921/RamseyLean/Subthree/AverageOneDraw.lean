import Subthree.AverageCovariance

/-! Replacing one draw by its mean costs at most the stability tolerance times the bound on the remaining factors. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

lemma interaction_identity (K : V → W → ℝ) (μ : Weights W) (ν : Weights V)
    (g : W → ℝ) (z : V → ℝ) :
    (ν.mean fun i => z i * interaction K μ (fun w => g w-μ.mean g) i) =
      μ.mean (fun w => g w * ν.mean (fun i => z i*K i w)) -
        μ.mean g * ν.mean (fun i => z i * profile K μ i) := by
  have he (i : V) :
      z i * interaction K μ (fun w => g w - μ.mean g) i =
      μ.mean (fun w => g w * (z i * K i w)) - μ.mean g * (z i * profile K μ i) := by
    simp only [profile,interaction,sub_mul,Weights.mean_sub,Weights.mean_scale,
      mul_sub,mul_left_comm (g _) (z i),mul_left_comm (μ.mean g) (z i)]
  simp only [he,Weights.mean_sub,Weights.mean_scale]
  rw [Weights.mean_comm ν μ]
  simp only [Weights.mean_scale]

lemma Regular.one_draw (h : Regular ν K μ ε) (he : 0 ≤ ε)
    (hg : ∀ w, 0 ≤ g w ∧ g w ≤ 1) {z : V → ℝ}
    (hl : 0 ≤ L) (hz : ∀ i, |z i| ≤ L) :
    μ.mean g * ν.mean (fun i => z i * profile K μ i) ≤
      μ.mean (fun w => g w * ν.mean (fun i => z i*K i w)) + L*ε := by
  obtain ⟨hh,ht⟩ := centered μ hg
  have hu := h.square hh ht
  have hv : (ν.mean fun i => z i ^ 2) ≤ L^2 := ν.mean_le fun i => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
  have hc := (Variation.cs ν z (interaction K μ (fun w => g w-μ.mean g))).trans
    (mul_le_mul hv hu (ν.mean_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
  rw [interaction_identity,← mul_pow] at hc
  have hk := (abs_le.mp ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg hl he)).mp
    ((sq_abs _).le.trans hc))).1
  linarith only [hk]

end Averaging

end Subthree
