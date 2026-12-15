import Subthree.SignEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! An exponential bound for a finite sign projection gives a dimension-free fourth moment. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {A B C p t : ℝ}

lemma scalar_exp (u : I → ℝ) : (law fair I).mean (fun z => exp (scalar u z)) ≤
    exp (lengthSq u / 2) := by
  have he (z : I → Bool) : exp (scalar u z) =
      joint (fun i b => exp (u i * sign b)) z := Real.exp_sum _ _
  simp only [he]
  rw [mean_joint,lengthSq,sum_div,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => fair.mean_nonneg fun _ => (exp_pos _).le)
  intro i _
  apply le_trans _ (Real.cosh_le_exp_half_sq _)
  apply le_of_eq
  simp [Weights.mean,fair,sign,Real.cosh_eq]
  ring

lemma scalar_abs (u : I → ℝ) : (law fair I).mean (fun z => exp (1 * |scalar u z|)) ≤
    2 * exp (lengthSq u / 2) := by
  have h (z : I → Bool) : exp (1 * |scalar u z|) ≤ exp (scalar u z) + exp (scalar (-u) z) := by
    have he : scalar (-u) z = -scalar u z := by simp [scalar]
    rw [one_mul,he]
    rcases le_total 0 (scalar u z) with hp|hp
    · rw [abs_of_nonneg hp]; exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos hp]; exact le_add_of_nonneg_left (exp_pos _).le
  apply ((law fair I).mean_mono h).trans
  rw [Weights.mean_add,two_mul]
  apply add_le_add (scalar_exp u)
  simpa [lengthSq] using scalar_exp (-u)

def fourthCost (B : ℝ) := Weighted.momentBound 1 (2 * exp (B / 2)) 4

lemma scalar_fourth (u : I → ℝ) (hu : lengthSq u ≤ B) :
    (law fair I).mean (fun z => scalar u z ^ 4) ≤ fourthCost B := by
  have h := (scalar_abs u).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (div_le_div_of_nonneg_right hu (by norm_num : 0 ≤ (2:ℝ)))) (by norm_num))
  simpa only [Even.pow_abs (by decide : Even 4),fourthCost] using
    Weighted.moment_of_exp zero_lt_one h 4

end Subthree.Signs
