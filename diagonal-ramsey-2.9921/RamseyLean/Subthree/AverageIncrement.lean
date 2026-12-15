import Subthree.RunCliqueFrequency

/-! Bounded energy increases yield a law stable under all further changes of density at most two. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

def Stable (F : Weights W → ℝ) (μ : Weights W) (a : ℝ) :=
  ∀ σ : Weights W, (∀ w, σ.mass w ≤ 2 * μ.mass w) → F σ ≤ F μ + a

lemma raise_or_stop (F : Weights W → ℝ) (θ : Weights W) (a : ℝ) (n : ℕ) :
    ∃ μ : Weights W, (∀ w, μ.mass w ≤ 2^n * θ.mass w) ∧
      (Stable F μ a ∨ F θ + n*a ≤ F μ) := by
  induction n with
  | zero => exact ⟨θ,by simp,Or.inr (by simp)⟩
  | succ n ih =>
    obtain ⟨μ,hμ,hh⟩ := ih
    by_cases hs : Stable F μ a
    · refine ⟨μ,fun w => (hμ w).trans ?_,Or.inl hs⟩
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (Nat.le_succ _)) (θ.nonneg _)
    have ht := hh.resolve_left hs
    unfold Stable at hs
    push Not at hs
    obtain ⟨σ,hσ,hf⟩ := hs
    refine ⟨σ,?_,Or.inr ?_⟩
    · intro w
      rw [pow_succ',mul_assoc]
      exact (hσ w).trans (mul_le_mul_of_nonneg_left (hμ w) (by norm_num))
    push_cast
    linarith only [ht,hf]

theorem stable_law (F : Weights W → ℝ) (θ : Weights W)
    (hθ : 0 ≤ F θ) (hb : ∀ σ, F σ ≤ b) (hn : b < n*a) :
    ∃ μ : Weights W, (∀ w, μ.mass w ≤ 2^n * θ.mass w) ∧ Stable F μ a := by
  obtain ⟨μ,hμ,hs⟩ := raise_or_stop F θ a n
  exact ⟨μ,hμ,hs.resolve_right (by intro h; linarith only [hθ,hb μ,h,hn])⟩

end Averaging

end Subthree
