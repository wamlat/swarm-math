import Subthree.CoarseWick

/-! Tensor products of two families preserve the moment condition, with no independence requirement. -/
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

def tensorRows (x : ∀ i, W i → Vec (K i)) (y : ∀ i, W i → Vec (I i)) :=
  fun i => productRows (x i) (y i)

lemma tensorRows_bound (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (K i))
    (y : ∀ i, W i → Vec (I i)) (p i : ℕ) :
    gramMoment (μ i) (tensorRows x y i) p ≤
      gramMoment (μ i) (x i) (2*p) + gramMoment (μ i) (y i) (2*p) := by
  unfold gramMoment
  rw [← Weights.avg_add]
  apply Weights.avg_mono
  intro v w
  rw [tensorRows,product_kernel,mul_pow,mul_comm 2 p,pow_mul,pow_mul]
  nlinarith [sq_nonneg (kernel (x i) v w^p - kernel (y i) v w^p)]

theorem tensorRows_moments (hx : HasMoments μ x) (hy : HasMoments μ y) :
    HasMoments μ (tensorRows x y) := by
  intro p
  apply (of_limit ((hx (2*p)).converges.add (hy (2*p)).converges)).mono
  apply Eventually.of_forall
  intro i
  rw [abs_of_nonneg (by rw [← power_square]; exact sq_nonneg _)]
  exact tensorRows_bound μ x y (2*p) i

end Subthree.Frob.Residual.Retain
