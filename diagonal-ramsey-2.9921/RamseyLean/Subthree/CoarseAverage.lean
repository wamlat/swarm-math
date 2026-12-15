import Subthree.CoarseProducts

/-! Bound a conditional tensor mean by two conditional second moments of Gram kernels. -/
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

lemma mean_from_gram (h : HasMoments μ x) (hp : 0 < prob μ E) :
    Tendsto (fun i => gramMoment (condition μ E i) (x i) 1)
      U (𝓝 (‖average h E‖^2)) := by
  apply ((average_lim h hp).pow 2).congr'
  filter_upwards with i
  simp only [mean_square,gramMoment,Weights.avg,kernel,pow_one]

theorem tensorRows_uniform {hx : HasMoments μ x} {hy : HasMoments μ y}
    (hu : Uniform (hx.rows Bool) M) (hv : Uniform (hy.rows Bool) N) :
    Uniform (tensorRows_moments hx hy) (√(M^2+N^2)) := by
  intro E
  rcases (prob_nn μ E).eq_or_lt with he|he
  · rw [average,← he,_root_.inv_zero,zero_smul,norm_zero]
    exact Real.sqrt_nonneg _
  have hg := (gram_lim hx Bool he).add (gram_lim hy Bool he)
  rw [Fintype.card_bool] at hg
  apply Real.le_sqrt_of_sq_le
  apply (le_of_tendsto_of_tendsto' (mean_from_gram (tensorRows_moments hx hy) he)
    hg (fun i => tensorRows_bound (condition μ E) x y 1 i)).trans
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hu E) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hv E) _)

end Subthree.Frob.Residual.Retain
