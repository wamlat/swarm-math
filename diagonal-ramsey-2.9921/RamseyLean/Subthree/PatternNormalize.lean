import Subthree.WitnessPairLower

/-! Write any column of signed multipliers as a constant minus a nonnegative multiple of a unit test. The constant is the smallest absolute bound on the column. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Pattern
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t : ℝ}

def UnitTest (r : W → ℝ) := ∀ i, r i ∈ Set.Icc (0:ℝ) 1

lemma factor (σ : Weights W) (f : W → ℝ) :
    ∃ j : ℝ, ∃ r : W → ℝ, UnitTest r ∧ 0 ≤ j ∧
      (∀ C : ℝ, (∀ i, |f i| ≤ C) → j ≤ C) ∧
      ∀ i, f i = j - 2*j*r i := by
  have hn : Nonempty W := by
    by_contra! he
    have hh := σ.total
    simp at hh
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun i => |f i|) univ_nonempty
  let j := |f x|
  have hj : 0 ≤ j := abs_nonneg _
  have he (i) : -j ≤ f i ∧ f i ≤ j := abs_le.mp (hx i (mem_univ _))
  refine ⟨j,fun i => (j-f i)/(2*j),?_,hj,fun _ h => h x,?_⟩
  · intro i
    have hi := he i
    refine ⟨div_nonneg (sub_nonneg.mpr hi.2) (by positivity),?_⟩
    rcases hj.eq_or_lt with hz|hz
    · simp [← hz]
    exact (div_le_one (by positivity)).mpr (by linarith only [hi.1])
  intro i
  rcases hj.eq_or_lt with hz|hz
  · rw [← hz,mul_zero,zero_mul,sub_zero]
    linarith only [(he i).1,(he i).2,hz]
  rw [mul_div_cancel₀ _ (by positivity : 2*j ≠ 0),sub_sub_cancel]


end Pattern

end Subthree
