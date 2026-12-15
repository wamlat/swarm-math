import Subthree.SamplingReplace

/-! Two distinct coordinates can be replaced in reverse chronological order. The error adds even for dependent samples. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {F : V → V → ℝ} {r s : Fin k}

lemma ordered_pair (hp : Process π₀ ρ D) (hrs : r < s)
    (h₁ : ∀ x, Stable ρ D (F x) ε) (h₂ : ∀ y, Stable ρ D (fun x => F x y) ε) :
    |π₀.mean (fun v => F (v r) (v s)) - ρ.avg F| ≤ 2*ε := by
  have ht : Past s (fun v : Fin k → V => F (v r)) :=
    fun _ _ h => congrArg F (h r hrs)
  rw [Weights.avg_rows,two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (replace_step hp ht (fun v => h₁ (v r))) (one hp (Stable.mean h₂) r))

lemma pair (hp : Process π₀ ρ D) (hrs : r ≠ s)
    (h₁ : ∀ x, Stable ρ D (F x) ε) (h₂ : ∀ y, Stable ρ D (fun x => F x y) ε) :
    |π₀.mean (fun v => F (v r) (v s)) - ρ.avg F| ≤ 2*ε := by
  rcases lt_or_gt_of_ne hrs with h|h
  · exact ordered_pair hp h h₁ h₂
  have ho := ordered_pair (F := fun x y => F y x) hp h h₂ h₁
  rw [ρ.avg_rows] at ho
  rw [ρ.avg_columns]
  exact ho

lemma Stable.sub {f g : V → ℝ} (hf : Stable ρ D f a) (hg : Stable ρ D g b) :
    Stable ρ D (fun v => f v - g v) (a+b) := by
  intro σ hσ
  rw [Weights.mean_sub,Weights.mean_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (hf σ hσ) (hg σ hσ))

lemma Stable.offset {f : V → ℝ} (hf : Stable ρ D f a) (x : ℝ) :
    Stable ρ D (fun v => f v - x) a := by
  intro σ hσ
  rw [Weights.mean_sub,Weights.mean_sub,Weights.mean_const,Weights.mean_const,
    sub_sub_sub_cancel_right]
  exact hf _ hσ


end Sampling

end Subthree
