import Subthree.PatternNormalize

/-! Use one normalizing constant and one unit test for each possible column pattern, including absent patterns. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Pattern
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t : ℝ}

def Follows (label : V → Z) (X : W → V → ℝ) :=
  ∀ y y', label y = label y' → ∀ i, X i y = X i y'

omit [Fintype V] [Fintype Z] in
lemma normalize (σ : Weights W) (hl : Follows label X) (hb : ∀ i y, |X i y| ≤ J y) :
    ∃ j : Z → ℝ, ∃ r : Z → W → ℝ, (∀ z, UnitTest (r z)) ∧
      (∀ y, j (label y) ∈ Set.Icc (0:ℝ) (J y)) ∧
      ∀ i y, X i y = j (label y) - 2*j (label y)*r (label y) i := by
  have h (z : Z) : ∃ b : ℝ, ∃ f : W → ℝ, UnitTest f ∧ ∀ y, label y = z →
      b ∈ Set.Icc (0:ℝ) (J y) ∧ ∀ i, X i y = b - 2*b*f i := by
    by_cases hz : ∃ y, label y = z
    · obtain ⟨y,hy⟩ := hz
      obtain ⟨b,f,hf,hb',hu,he⟩ := factor σ (fun i => X i y)
      refine ⟨b,f,hf,?_⟩
      intro w hw
      have hh := hl w y (hw.trans hy.symm)
      exact ⟨⟨hb',hu _ (fun i => by rw [← hh]; exact hb i w)⟩,
        fun i => (hh i).trans (he i)⟩
    exact ⟨0,fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,fun y hy => (hz ⟨y,hy⟩).elim⟩
  choose j r hr using h
  exact ⟨j,r,fun z => (hr z).1,fun y => ((hr _).2 y rfl).1,
    fun i y => ((hr _).2 y rfl).2 i⟩


end Pattern

end Subthree
