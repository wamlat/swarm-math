import Subthree.CoarseAverage

/-! The fourth tensor bound gives the conditional second moment bound needed for the square features. -/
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
variable {T : Event W} {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}
open Localize (productRows product_kernel)
variable {E : Event W} {M N : ℝ} {h : HasMoments μ x}

theorem tensorRows_square {hy : HasMoments μ y} (hu : Uniform (hy.rows Corners) M) :
    Uniform ((tensorRows_moments hy hy).rows Bool) |M| := by
  intro E
  rcases (prob_nn μ E).eq_or_lt with he|he
  · simp [average,← he]
  have ho := gram_lim (tensorRows_moments hy hy) Bool he
  have ht := gram_lim hy Corners he
  rw [Fintype.card_bool] at ho
  rw [show Fintype.card Corners = 4 by simp [Corners]] at ht
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) (hu E) 2)
  apply le_of_tendsto_of_tendsto' ho ht
  intro i
  apply Weights.avg_mono
  intro u v
  rw [tensorRows,product_kernel,← sq,← pow_mul]

end Subthree.Frob.Residual.Retain
