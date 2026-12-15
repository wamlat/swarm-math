import Subthree.LabelGram

/-! An upper bound depending only on the prescribed growth envelopes
of the two initial observations. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Overlaps Labels Observe

variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

open Mixed

variable {a a' b b' : ℝ}

lemma trace_mono (hg : Family ν g n m D) (hb : b ≤ b') :
    traceBound n m D τ b ≤ traceBound n m D τ b' := by
  have hd := hg.constant
  have hs := speed_pos hd
  have hl := Rates.log_nn n
  have hp : 0 ≤ shortCost n D D := by unfold shortCost; positivity
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (length_increase hg hb τ) (Nat.cast_nonneg _)) hp

variable [DecidableEq L]

lemma budget_mono (hf : Family μ f n k C) (hg : Family ν g n m D)
    (ha : a ≤ a') (hb : b ≤ b') :
    budget n k m C D τ a b ≤ budget n k m C D τ a' b' := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hk := (sq_nonneg _).trans (gram_energy hf)
  have hm := (sq_nonneg _).trans (gram_energy hg)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (bound_mono hf.width hf.constant τ ha n) (by positivity))
    (mul_le_mul_of_nonneg_left (trace_mono hg hb) (by positivity))) (by norm_num)

variable [DecidableEq W] [DecidableEq V] {r z : W → W} {s w : V → V}

theorem error_bound (hf : Family μ f n k C) (hg : Family ν g n m D)
    (hx : Accurate μ f n k C τ r z) (hy : Accurate ν g n m D τ s w)
    (ha : size r ≤ a) (hb : size s ≤ b) :
    ‖rows μ f * (rows ν g)ᵀ -
      rows μ (residual μ z f) * (rows ν (residual ν w g))ᵀ -
      rows μ (estimates μ z f) * (rows ν (estimates ν w g))ᵀ‖^2 ≤
        doubleCost n k m C D τ a b := by
  rw [← match_rows,← match_rows,← match_rows,← encode_sub,← encode_sub,encode_norm]
  exact (separate hf hg hx hy).trans (mul_le_mul_of_nonneg_left (add_le_add
    (budget_mono hf hg ha hb) (budget_mono hg hf hb ha)) (by norm_num))

end Subthree.Frob
