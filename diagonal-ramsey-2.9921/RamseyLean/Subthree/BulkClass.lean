import Subthree.WitnessProbe

/-! A uniform estimate on every column subset gives the weighted estimate with the additive error paid once. -/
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

lemma weight {z : V → ℝ} (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) D) (hd : 0 ≤ D)
    (H : ∀ S : V → Prop, ∀ [DecidablePred S],
      ν.mean (fun y => if S y then z y else 0) ≤
        b * (1 + ν.mean (fun y => if S y then C else 0))) :
    ν.mean (fun y => g y * z y) ≤ b * (D + ν.mean g * C) := by
  classical
  let S := fun y => b*C ≤ z y
  have he (y) : g y * z y - b*(g y*C) ≤
      D*((if S y then z y else 0) - b*(if S y then C else 0)) := by
    by_cases hy : S y
    · simp only [hy,↓reduceIte]
      have hm := mul_le_mul_of_nonneg_right (hg y).2 (sub_nonneg.mpr (show b*C ≤ z y from hy))
      linarith only [hm]
    simp only [hy,↓reduceIte,mul_zero,sub_zero]
    have hm := mul_le_mul_of_nonneg_left (le_of_not_ge (show ¬ b*C ≤ z y from hy)) (hg y).1
    linarith only [hm]
  have hh := ν.mean_mono he
  rw [Weights.mean_sub,Weights.mean_scale,Weights.mean_right,Weights.mean_scale,
    Weights.mean_sub,Weights.mean_scale] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (H S) hd]


end Bulk

end Subthree
