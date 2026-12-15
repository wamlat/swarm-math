import Subthree.BudgetEstimates

/-! Uniform approximation to the uncompressed linear form at the inverse square root rate. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

variable {d' b' a' C' : ℝ}
open Weighted (momentBound)

variable {D}
namespace Budget
variable (h : Budget u η c d b a C d' b' a' C' B)
include h

theorem linear_bound (hf : D.Cut n t F) (hx : Prior μ x n d b a C) (ht : 1 ≤ t)
    (hi : Weighted.Input μ ν T n r u η c) :
    √t*nuclear (encode μ ν (D.q n F T) - encode μ ν (D.q₀ n T)) ≤ B*n := by
  have hN : ‖encode μ μ D.N‖ ≤ productSize a C := D.N_bound hx
  have hu := (norm_nonneg _).trans hN
  have he : √t*D.error F ≤ linearPrice b a C := by
    apply (D.error_rate hf ht hx).trans
    unfold linearPrice
    gcongr <;> exact higher_prior hx _
  apply (mul_le_mul_of_nonneg_left (D.linear_distance hf hi.op hi.budget.le)
    (Real.sqrt_nonneg _)).trans
  rw [show √t*(√(Weighted.cost u η c)*(n*D.error F)) =
    √(Weighted.cost u η c)*(√t*D.error F)*n by ring]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left he
    (Real.sqrt_nonneg _)).trans h.linear) hi.power.le

theorem replace_bound (hi : Weighted.Input μ ν T n r u η c)
    (hx : kernel x = Weighted.gram ν T r) (hp : Prior μ x n d b a C) (hs : 1 ≤ s)
    (D : Band μ x) :
    ∃ R : W → W → ℝ, (∀ i j, |R i j| ≤ s^3) ∧
      s^3*nuclear (encode μ ν (Weighted.comp μ R T) - encode μ ν (D.q₀ n T)) ≤ B*n := by
  obtain ⟨R,hR,hr⟩ := D.truncated_trace hi hx hp hs
  rw [← mul_assoc] at hr
  exact ⟨R,hR,hr.trans (mul_le_mul_of_nonneg_right h.replacement hi.power.le)⟩

end Budget

end Band

end Residual

end Subthree.Frob
