import Subthree.PredictedCounts

/-! Approximating counts and comparing predictions under a refinement.
The bounds require accurate observations for the indicated lists only. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Labels Observe
open scoped Topology

namespace Mixed
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

def err (μ : Weights W) (ν : Weights V) (F : W → V → ℝ) :=
  μ.mean fun i => ν.mean (fun j => F i j ^ 2)

lemma two_terms (μ : Weights W) (ν : Weights V) {F : W → V → ℝ} {a c : W → L → ℝ}
    {b d : V → L → ℝ} (he : ∀ i j, F i j = matchesAt a b i j + matchesAt c d i j) :
    err μ ν F ≤ 2*(entryEnergy μ ν a b + entryEnergy ν μ d c) := by
  rw [swap_energy ν μ,entryEnergy,entryEnergy,← Weights.mean_add,← Weights.mean_scale]
  apply μ.mean_mono
  intro i
  rw [← Weights.mean_add,← Weights.mean_scale]
  apply ν.mean_mono
  intro j
  rw [he]
  nlinarith only [sq_nonneg (matchesAt a b i j - matchesAt c d i j)]

variable [DecidableEq W] [DecidableEq V]
  {r z z' : W → W} {s w w' : V → V}
variable [DecidableEq L]

def doubleCost (n k m : ℕ) (C D τ a b : ℝ) :=
  2*(budget n k m C D τ a b + budget n m k D C τ b a)

theorem separate (hf : Family μ f n k C) (hg : Family ν g n m D)
    (ha : Accurate μ f n k C τ r z) (hb : Accurate ν g n m D τ s w) :
    err μ ν (fun i j => matchesAt f g i j -
      matchesAt (residual μ z f) (residual ν w g) i j -
      matchesAt (estimates μ z f) (estimates ν w g) i j) ≤
    doubleCost n k m C D τ (size r) (size s) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (control hf ha hb)
    (control hg hb ha)) (by norm_num : (0:ℝ) ≤ 2))
  apply two_terms
  intro i j
  simp only [matchesAt,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  unfold residual
  ring

theorem refinement (hf : Family μ f n k C) (hg : Family ν g n m D)
    (ha : Accurate μ f n k C τ r z) (hb : Accurate ν g n m D τ s w)
    {s' : V → V} (hb' : Accurate ν g n m D τ s' w')
    (hz : Refines z' z) (hw : Refines w' w) :
    err μ ν (fun i j => matchesAt (estimates μ z' f) (estimates ν w' g) i j -
      matchesAt (estimates μ z f) (estimates ν w g) i j) ≤
    2*(budget n k m C D τ (size r) (size s') + budget n m k D C τ (size s) (size r)) := by
  have h₁ := (increment_energy μ ν hz f _).trans (control hf ha hb')
  have h₂ := (increment_energy ν μ hw g _).trans (control hg hb ha)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2))
  apply two_terms
  intro i j
  simp only [matchesAt,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  unfold increment
  ring

theorem double_rate (k m : ℕ) (C D : ℝ) {a b : ℕ → ℝ} (ha : Rates.Slow a) (hb : Rates.Slow b) :
    Rates.Rapid (fun n => doubleCost n k m C D (Rates.penalty n) (a n) (b n)) :=
  ((budget_rate k m C D ha hb).add (budget_rate m k D C hb ha)).const _

end Mixed
end Subthree
