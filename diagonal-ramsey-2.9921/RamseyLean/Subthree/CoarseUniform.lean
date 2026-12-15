import Subthree.RunMixedHierarchy

/-! Uniform bounds for the full average of any tensor modeled on a common sequence of partitions. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}
open Wick Cells.Level
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {h : HasMoments μ x}
  {E : Event W} {M : ℝ}

lemma indicator_prediction (P : Level W) (μ : ∀ i, Weights (W i)) (E : Event W)
    (G : Event W → Space (Cols K)) (hg : ∀ D, ‖G D‖ ≤ M) :
    ‖P.predict μ G (Cells.indicator E)‖ ≤ prob μ E * M := by
  unfold predict
  apply (norm_sum_le _ _).trans
  have he := P.integral_sum μ (Cells.indicator E)
  rw [prob,← he,Finset.sum_mul]
  exact sum_le_sum fun a _ => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (P.integral_mark μ E a)]
    exact mul_le_mul_of_nonneg_left (hg _) (P.integral_mark μ E a)

theorem predicted_uniform (hp : Predicts μ L (model Z) (actual h))
    (hz : ∀ T, ‖Ultra.image (Z T)‖ ≤ M) : Uniform h M := by
  intro E
  have he : ‖total h E‖ ≤ prob μ E * M :=
    le_of_tendsto' (hp (Cells.indicator E)).norm
      fun l => indicator_prediction (L l) μ E (model Z) hz
  rcases (prob_nn μ E).eq_or_lt with ht|ht
  · rw [average,← ht,_root_.inv_zero,zero_smul,norm_zero]
    exact (norm_nonneg _).trans (hz E)
  rw [average,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht]
  exact he

end Subthree.Frob.Residual.Retain
