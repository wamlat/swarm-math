import Subthree.RootedQuantization

/-! The cell mean minimizes limiting mean square loss among all predictions using the same finite observation. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells

variable (h : HasMoments μ x) (P : Level W) (z : Seq (Cols I))

lemma scalar_loss (f : P.Label → ℝ) :
    Tendsto (fun i => (μ i).mean fun w => (⟪z.val i,x i w⟫ - f (P.tag i w))^2) U
      (𝓝 (second μ x z - variance h P (image z) +
        (P.law μ).mean (fun a => (⟪image z,P.value h a⟫ - f a)^2))) := by
  have hv (a : ℝ) (i : ℕ) : (a • z).val i = a • z.val i := rfl
  have ht := P.vector_lim h (fun a => f a • z)
  simp only [hv,Ultra.image_smul,real_inner_smul_left] at ht
  have hr := ((h.second_limit z).sub (ht.const_mul 2)).add
    (P.law_lim μ fun a => f a ^ 2)
  have he (a b : ℝ) : (a-b)^2 = a^2 - 2*(b*a) + b^2 := by ring
  simp only [he,variance,Weights.mean_add,Weights.mean_sub,Weights.mean_scale]
  convert hr using 2
  · rfl
  ring

lemma optimal (P : Level W) {δ : ℝ} (f : P.Label → ℝ)
    (hf : ∀ i w, (⟪z.val i,x i w⟫ - f (P.tag i w))^2 ≤ δ*(1+⟪z.val i,x i w⟫^4)) :
    second μ x z - variance h P (image z) ≤
      δ*(1+limit fun i => evaluation (μ i) (x i) (z.val i) 4) := by
  apply le_trans (le_add_of_nonneg_right ((P.law μ).mean_nonneg
    (fun a => sq_nonneg (⟪image z,P.value h a⟫ - f a))))
  apply le_of_tendsto_of_tendsto' (scalar_loss h P z f)
    (((h.evaluation z 2).converges.const_add 1).const_mul δ)
  intro i
  exact ((μ i).mean_mono (hf i)).trans_eq (by
    rw [Weights.mean_scale,Weights.mean_add,Weights.mean_const]; rfl)

end Subthree.Frob.Tensor.Rooted
