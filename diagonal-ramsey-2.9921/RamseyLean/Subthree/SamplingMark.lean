import Subthree.WitnessShort

/-! Factor a product of independent draws with one marked coordinate, including the zero-factor case. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {W Y : Type} [Fintype W] [Fintype Y]
  {η : Weights W} {ν : Weights Y} {A : W → Y → ℝ} {T : V → W → Y → ℝ}
  {law : Weights (Fin (k*m) → V)} {r s : Fin k}

variable {L X : W → Y → ℝ} {p f : W → ℝ} {g : Y → ℝ}
  {γ : Weights Y} {w : V → W → ℝ} {H : V → Y → ℝ} {B C : ℝ}

lemma prod_mark (f : Fin k → ℝ) (z : ℝ) (r : Fin k) :
    (∏ t, f t)*z = ∏ t, if t = r then f t*z else f t := by
  rw [← mul_prod_erase univ f (mem_univ r),← mul_prod_erase univ
    (fun t => if t = r then f t*z else f t) (mem_univ r),mul_right_comm]
  rw [ite_eq_left rfl]
  congr 1
  apply prod_congr rfl
  intro t ht
  exact (ite_eq_right (mem_erase.mp ht).1).symm

lemma draws_mark (ω : Weights V) (f : Fin k → V → ℝ) (z : V → ℝ) (r : Fin k) :
    (draws k ω).mean (fun a => (∏ t, f t (a t))*z (a r)) =
      ω.mean (fun b => f r b*z b) * ∏ t ∈ univ.erase r, ω.mean (f t) := by
  let g := fun t b => if t = r then f t b*z b else f t b
  have he (a : Fin k → V) : (∏ t, f t (a t))*z (a r) = ∏ t, g t (a t) := by
    rw [prod_mark _ _ r]
    apply prod_congr rfl
    intro t _
    by_cases h : t = r <;> simp [g,h]
  simp_rw [he]
  rw [Coupling.draws_prod ω k g,← mul_prod_erase univ _ (mem_univ r)]
  have hg : g r = fun b => f r b*z b := by ext; simp [g]
  rw [hg]
  congr 1
  apply prod_congr rfl
  intro t ht
  rw [show g t = f t by ext; simp [g,(mem_erase.mp ht).1]]


end Sampling

end Subthree
