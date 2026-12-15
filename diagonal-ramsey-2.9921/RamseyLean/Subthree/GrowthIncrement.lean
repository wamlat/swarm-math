import Subthree.GrowthAction

/-! The increase of column mass in a single draw, stopped after the mass exceeds two. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Growth
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t n : ℝ}

def Tilt (L X : W → V → ℝ) (n : ℝ) :=
  ∃ f : W → ℝ, Pattern.UnitTest f ∧ ∀ i y, X i y = 1 + f i * L i y / n

def total (ν : Weights V) (g : V → ℝ) (X : W → V → ℝ) (i : W) :=
  ν.mean fun y => g y * X i y

omit [Fintype W] in
lemma identity (ν : Weights V) (g : V → ℝ) {i : W}
    (he : ∀ y, X i y = 1 + a * L i y / n) :
    total ν g X i = ν.mean g + a * Ent.action ν L g i / n := by
  rw [total,Ent.action,div_eq_mul_inv,← Weights.mean_scale,← Weights.mean_right,← Weights.mean_add]
  exact Ent.eq_mean _ fun y _ => by rw [he y]; ring

theorem increment_tail (H : Ent.Restricted μ ν L u δ c) (ds : Ent.Density σ μ h)
    (ht : 0 ≤ t) (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) (exp t))
    (hn : 0 < n) (hX : Tilt L X n) (hb : 0 ≤ b) :
    σ.mean (fun i => Sampling.hit (ν.mean g ≤ 2 ∧
      ν.mean g + cutoff u δ c h t b / n < total ν g X i)) ≤ 3*exp (-b) := by
  by_cases hm : ν.mean g ≤ 2
  · obtain ⟨w,hw,he⟩ := hX
    apply le_trans _ (action_tail H ds ht hg hm b)
    apply σ.mean_mono
    intro i
    by_cases ho : cutoff u δ c h t b < Ent.action ν L g i
    · rw [Sampling.hit_one ho]
      exact (Sampling.hit_mem _).2
    have hl := (mul_le_mul_of_nonneg_left (le_of_not_gt ho) (hw i).1).trans
      (mul_le_of_le_one_left (cutoff_nn H ds.nn ht hb) (hw i).2)
    have hh : total ν g X i ≤ ν.mean g + cutoff u δ c h t b / n :=
      (identity ν g (he i)).trans_le (add_le_add le_rfl (div_le_div_of_nonneg_right hl hn.le))
    rw [Sampling.hit_zero (fun h => not_lt_of_ge hh h.2)]
    exact (Sampling.hit_mem _).1
  exact σ.mean_le fun _ => (Sampling.hit_zero (fun h => hm h.1)).trans_le (by positivity)


end Growth

end Subthree
