import Subthree.AverageStability

/-! Symmetric changes of a finite law by a bounded centered test. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

lemma perturb (μ : Weights W) (hf : ∀ w, |f w| ≤ 1) (hz : μ.mean f = 0) :
    ∃ σ : Weights W, (∀ w, σ.mass w ≤ 2*μ.mass w) ∧
      ∀ g, σ.mean g = μ.mean g + μ.mean (fun w => f w*g w) := by
  have hn : ∀ w, 0 ≤ 1 + f w := by
    intro w
    linarith only [(abs_le.mp (hf w)).1]
  have ht : μ.mean (fun w => 1 + f w) = 1 := by
    rw [Weights.mean_add,Weights.mean_const,hz,add_zero]
  refine ⟨μ.change _ hn ht,?_,?_⟩
  · intro w
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (hf w)).2]) (μ.nonneg w)
  intro g
  simp only [Weights.mean,Weights.change,mul_assoc,add_mul,one_mul,mul_add,sum_add_distrib]

lemma centered (μ : Weights W) (hg : ∀ w, 0 ≤ g w ∧ g w ≤ 1) :
    (∀ w, |g w - μ.mean g| ≤ 1) ∧ μ.mean (fun w => g w - μ.mean g) = 0 := by
  constructor
  · have ha := μ.mean_nonneg (f := g) (fun w => (hg w).1)
    have hb := μ.mean_le (f := g) (fun w => (hg w).2)
    intro w
    exact abs_le.mpr ⟨by linarith only [hb,(hg w).1],by linarith only [ha,(hg w).2]⟩
  rw [Weights.mean_sub,Weights.mean_const,sub_self]

end Averaging

end Subthree
