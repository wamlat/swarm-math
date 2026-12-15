import Subthree.SamplingBlock

/-! Average the replacement estimates within a block and over every pair of distinct blocks. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

lemma average_const {f : V → ℝ} (h : ∀ v, |f v - c| ≤ ε) : |μ.mean f - c| ≤ ε := by
  simpa only [Weights.mean_const] using average_error (μ := μ) (g := fun _ => c)
    (f := f) (fun v _ => h v)

variable {law : Weights (Fin (k*m) → V)} {r s : Fin k}

lemma single_block (hp : Process law ρ D) {f : V → ℝ} (hf : Stable ρ D f ε)
    (ω : Weights (Fin m)) (r : Fin k) :
    |law.mean (fun v => block ω r v f) - ρ.mean f| ≤ ε := by
  unfold block
  rw [law.mean_comm ω]
  exact average_const fun _ => one hp hf _

lemma block_pair (hp : Process law ρ D) (hrs : r ≠ s)
    {F : V → V → ℝ} (h₁ : ∀ x, Stable ρ D (F x) ε)
    (h₂ : ∀ y, Stable ρ D (fun x => F x y) ε) (ω : Weights (Fin m)) :
    |law.mean (fun v => twoBlocks ω r s v F) - ρ.avg F| ≤ 2*ε := by
  unfold twoBlocks
  rw [law.mean_comm ω]
  apply average_const
  intro x
  rw [law.mean_comm ω]
  exact average_const fun y => pair hp (distinct hrs x y) h₁ h₂


end Sampling

end Subthree
