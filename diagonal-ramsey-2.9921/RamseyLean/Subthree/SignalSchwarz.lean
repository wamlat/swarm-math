import Subthree.RunJumpVersion

/-! Cauchy–Schwarz for a simultaneous average over columns and sum over labels. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins Filter
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a : V → I → ℝ} {b B δ C D : ℝ} {n k m : ℕ}

lemma scaled_response (ν : Weights V) (n : ℕ) (x z : V → I → ℝ) :
    (∑ p : V × I, (√((n:ℝ)⁻¹ * ν.mass p.1) * x p.1 p.2) *
      (√((n:ℝ)⁻¹ * ν.mass p.1) * z p.1 p.2)) =
    (n:ℝ)⁻¹ * ν.mean (fun y => ∑ l, x y l * z y l) := by
  rw [Fintype.sum_prod_type,Weights.mean,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (mul_nonneg (by positivity) (ν.nonneg _)),mul_assoc]

lemma response_cs (ν : Weights V) (n : ℕ) (x z : V → I → ℝ)
    (hx : (n:ℝ)⁻¹ * ν.mean (fun y => ∑ l, x y l ^ 2) ≤ C)
    (hz : (n:ℝ)⁻¹ * ν.mean (fun y => ∑ l, z y l ^ 2) ≤ D) :
    (n:ℝ)⁻¹ * ν.mean (fun y => ∑ l, x y l * z y l) ≤ √C * √D := by
  rw [← scaled_response]
  apply (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
  simp only [sq,scaled_response] at hx hz ⊢
  exact mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hz)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end Subthree.Labels
