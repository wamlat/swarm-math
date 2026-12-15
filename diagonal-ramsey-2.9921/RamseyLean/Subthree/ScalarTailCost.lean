import Subthree.ScalarRestriction

/-! The bounded part is controlled on a rare output set and the remainder by the global operator norm. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {A B C p t : ℝ}

open Weighted
variable {f : V → ℝ} {k : W → ℝ} {D : V → I → ℝ}

lemma scalar_restricted (h : Fourth μ ν L C) (hp : 0 ≤ p) (hop : Op μ ν L p)
    (ht : 0 < t) (hk : ∀ i, k i = 0 ∨ k i = 1) (f : V → ℝ) :
    μ.mean (fun i => k i * action ν L f i ^ 2) ≤
      2*t^2 * √(μ.mean k * C) + 2*(p*((t^2)⁻¹ * ν.mean (fun y => f y ^ 4))) := by
  let g := fun y => trim t (f y)
  let r := fun y => f y - t * g y
  have hr : energy ν r ≤ (t^2)⁻¹ * ν.mean (fun y => f y^4) := by
    rw [← Weights.mean_scale]
    exact ν.mean_mono fun y => trim_loss ht _
  have he (i : W) : action ν L r i = action ν L f i - t * action ν L g i := by
    simp only [action,r,mul_sub,Weights.mean_sub,mul_left_comm (L i _) t,Weights.mean_scale]
  have hu (i : W) : k i * action ν L f i^2 ≤ 2*t^2*(k i * action ν L g i ^ 2) +
      2*action ν L r i ^ 2 := by
    rcases hk i with hc|hc
    · rw [hc,zero_mul,zero_mul,mul_zero,zero_add]
      positivity
    rw [hc,one_mul,one_mul,he]
    nlinarith only [sq_nonneg (action ν L f i - 2*t*action ν L g i)]
  apply (μ.mean_mono hu).trans
  rw [Weights.mean_add,Weights.mean_scale,Weights.mean_scale]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.restrict (fun _ => trim_unit ht _) hk)
    (by positivity)) (mul_le_mul_of_nonneg_left
      ((hop r).trans (mul_le_mul_of_nonneg_left hr hp)) (by norm_num))

omit [Fintype W] [DecidableEq I] in
lemma scalar_action (ν : Weights V) (L : W → V → ℝ) (D : V → I → ℝ)
    (z : I → Bool) (i : W) :
    action ν L (fun y => scalar (D y) z) i = scalar (imageRow ν L D i) z := by
  simp only [action,scalar,imageRow,mul_sum,Labels.mean_fin,← Weights.mean_right,mul_assoc]

end Subthree.Signs
