import Subthree.MixedIdentity

/-! Quantitative mixed estimate of §8 with different observations.
All error terms are expressed using the initial partition sizes. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Labels Observe
open scoped Topology

namespace Mixed
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

variable [DecidableEq L] [DecidableEq W] [DecidableEq V]
  {r z : W → W} {s w : V → V}

def residual (μ : Weights W) (z : W → W) (f : W → L → ℝ) (i : W) (l : L) :=
  f i l - estimates μ z f i l

omit [DecidableEq L] [Fintype L] in
lemma joint_residual (μ : Weights W) (n : ℕ) (z : W → W) (f : W → L → ℝ) :
    joint μ n (residual μ z f) (residual μ z f) =
      fun l q => joint μ n f f l q - joint μ n (estimates μ z f) (estimates μ z f) l q :=
  funext fun l => funext fun q => subtract_residual μ z f n l q

omit [DecidableEq W] in
lemma total (hf : Family μ f n k C) :
    sumSq (joint μ n f f) ≤ (n:ℝ)^2 * massBound k C := by
  simpa only [sumSq,add_self_div_two] using hf.frobenius_bound hf

def traceBound (n m : ℕ) (D τ b : ℝ) :=
  shortCost n D D * (n*lengthBound n m D τ b)

omit [DecidableEq W] [DecidableEq L] in
theorem exposed_cost (hf : Family μ f n k C) (hh : Accurate ν g n m D τ s w) :
    let v := estimates ν w g
    exposed (joint μ n f f) (joint ν n v v) (cutoff C C n) ≤ traceBound n m D τ (size s) := by
  intro v
  have h := cost_lt hf.constant hf.constant hf.power
  apply (hh.fractional.sparse (joint_swap μ n f f) (fun l => (hf.degree hf l h).le)).trans
  rw [trace_eq]
  have hd := hh.fractional.constant
  have hs := speed_pos hd
  have hl := Rates.log_nn n
  have hp : 0 ≤ shortCost n D D := by unfold shortCost; positivity
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh.length (Nat.cast_nonneg _)) hp

def upper (n k m : ℕ) (C D τ a b : ℝ) :=
  2*(Residual.bound n k C τ a * ((n:ℝ)^2 * massBound m D) +
    ((n:ℝ)^2 * massBound k C) * traceBound n m D τ b)

theorem mixed_cost (hf : Family μ f n k C) (ha : Accurate μ f n k C τ r z)
    (hb : Accurate ν g n m D τ s w) :
    ((n:ℝ)^2 * entryEnergy μ ν (residual μ z f) (estimates ν w g))^2 ≤
      upper n k m C D τ (size r) (size s) := by
  let S := joint μ n f f
  let T := joint μ n (estimates μ z f) (estimates μ z f)
  let P := joint ν n (estimates ν w g) (estimates ν w g)
  let ω := cutoff C C n
  rw [identity,joint_residual]
  apply (split_bound S T P ω).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hu : 0 ≤ Residual.error S T ω := sumSq_nn (remainder S T ω)
  have hv : 0 ≤ exposed S P ω := (selected_sq S P ω) ▸ (sumSq_nn (selected S P ω))
  have he := Residual.accurate hf ha
  exact add_le_add (mul_le_mul he (total hb.fractional) (sumSq_nn _) (hu.trans he))
    (mul_le_mul (total hf) (exposed_cost hf hb) hv ((sumSq_nn _).trans (total hf)))

end Mixed
end Subthree
