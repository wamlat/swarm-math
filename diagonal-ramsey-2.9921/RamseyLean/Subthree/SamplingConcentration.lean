import Subthree.SamplingTail

/-! Two-sided concentration of the empirical block average around the average of its successive conditional means. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {f : V → ℝ} {B h : ℝ}
  {τ : Fin k → (Fin k → V) → Weights V} {S : Finset (Fin k)}

def fluctuation (m : ℕ) (B ε : ℝ) := 2*exp (-(m*ε^4)/(32*B^2))

theorem spread_tail (ht : ∀ u, Step π₀ ρ D u (τ u))
    (hf : ∀ v, |f v| ≤ B) (hb : 0 < B) (ε : ℝ)
    {I : Fin m → Fin k} (hi : Function.Injective I) :
    π₀.mean (fun v => hit ((ε^2/2)*m < |spread τ f I v|)) ≤ fluctuation m B ε := by
  let t := ε^2/(8*B^2)
  have h₁ := spread_exp ht hf t hi
  have h₂ := spread_exp ht hf (-t) hi
  rw [neg_sq] at h₂
  apply (tail_bound (by unfold t; positivity : 0 ≤ t) h₁ h₂ _).trans_eq
  unfold fluctuation t
  congr 2
  field_simp
  ring

def forecast (ω : Weights (Fin m)) (τ : Fin (k*m) → (Fin (k*m) → V) → Weights V)
    (r : Fin k) (v : Fin (k*m) → V) (f : V → ℝ) :=
  ω.mean fun x => (τ (index r x) v).mean f

variable {law : Weights (Fin (k*m) → V)}
  {Q : Fin (k*m) → (Fin (k*m) → V) → Weights V}

theorem block_tail (ht : ∀ u, Step law ρ D u (Q u)) (hm : 0 < m)
    (hf : ∀ v, |f v| ≤ B) (hb : 0 < B) (ε : ℝ) (r : Fin k) :
    law.mean (fun v => hit (ε^2/2 <
      |block (uniform hm) r v f - forecast (uniform hm) Q r v f|)) ≤ fluctuation m B ε := by
  have hm' : 0 < (m:ℝ) := by positivity
  apply le_trans _ (spread_tail ht hf hb ε (injective r))
  apply le_of_eq
  congr 1
  funext v
  rw [block,forecast,← Weights.mean_sub,uniform_formula,abs_div,abs_of_pos hm',
    lt_div_iff₀ hm']
  rfl


end Sampling

end Subthree
