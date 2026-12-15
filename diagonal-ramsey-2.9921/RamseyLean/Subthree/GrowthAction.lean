import Subthree.GrowthPadding

/-! An upper tail for signed actions on a test of mass at most two. The exponent includes the log density of the row law. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Growth
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t n : ℝ}

def cutoff (u δ c h t b : ℝ) := (h+Ent.C u δ*(t+2)+b)/(c/4)

lemma cutoff_nn (H : Ent.Restricted μ ν L u δ c) (hh : 0 ≤ h) (ht : 0 ≤ t) (hb : 0 ≤ b) :
    0 ≤ cutoff u δ c h t b := by
  have := H.const
  have := H.param
  unfold cutoff
  positivity

theorem action_tail (H : Ent.Restricted μ ν L u δ c) (ds : Ent.Density σ μ h)
    (ht : 0 ≤ t) (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) (exp t)) (hm : ν.mean g ≤ 2) (b : ℝ) :
    σ.mean (fun i => Sampling.hit (cutoff u δ c h t b < Ent.action ν L g i)) ≤
      3*exp (-b) := by
  obtain ⟨ρ,ha,hk,he⟩ := padded ht hg hm
  let f := fun i => c/2 * ρ.mean (L i) - Ent.B u δ ρ ν
  have hh := (ds.change f).trans (H.exponential ρ ha)
  have hx (i) : Sampling.hit (cutoff u δ c h t b < Ent.action ν L g i) ≤
      exp (f i-h) * exp (-b) := by
    by_cases hi : cutoff u δ c h t b < Ent.action ν L g i
    · rw [Sampling.hit_one hi,← Real.exp_add,Real.one_le_exp_iff]
      have hc := H.param
      rw [cutoff,div_lt_iff₀ (by positivity),Ent.action,he _ (H.centred i)] at hi
      unfold f Ent.B
      linarith only [hi,mul_le_mul_of_nonneg_left hk H.const.le]
    rw [Sampling.hit_zero hi]
    positivity
  apply (σ.mean_mono hx).trans
  rw [Weights.mean_right]
  exact mul_le_mul_of_nonneg_right hh (exp_pos _).le


end Growth

end Subthree
