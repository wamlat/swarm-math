import Subthree.CellProducts

/-! Replace the linear tests one at a time in any fixed product, with an arbitrary bounded multiplier. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

namespace Level
variable {P Q R : Level W}
variable {h : HasMoments μ x} {p : ℕ → Level W}
  (hp : Exhausts h p b) (hu : Uniform h M)

include hp hu in
omit [Fintype A] in
theorem Exhausts.replace (s : Finset A) (z : A → Seq (Cols I))
    {f : ∀ _ : ℕ, ∀ i, W i → ℝ} (hf : ∀ᶠ k : ℕ × ℕ in successive,
      ∀ w, |f k.1 k.2 w| ≤ a) :
    Tendsto (fun k : ℕ × ℕ =>
      (μ k.2).mean (fun w => f k.1 k.2 w * ∏ j ∈ s, ⟪(z j).val k.2,x k.2 w⟫) -
      (μ k.2).mean (fun w => f k.1 k.2 w * ∏ j ∈ s, (p k.1).pred h (z j) k.2 w))
      successive (𝓝 0) := by
  induction s using Finset.induction_on generalizing f a with
  | empty => simp only [prod_empty,sub_self]; exact tendsto_const_nhds
  | @insert j s hj ih =>
    let g := fun l i w => f l i w * (p l).pred h (z j) i w
    have hg : ∀ᶠ k : ℕ × ℕ in successive, ∀ w,
        |g k.1 k.2 w| ≤ a * (‖Ultra.image (z j)‖ * M) := by
      filter_upwards [hf] with k hk
      intro w
      simp only [g,abs_mul]
      exact mul_le_mul (hk w) (pred_bound hu _ _ _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (hk w))
    have he := (hp.mixed_prod hu s z (z j) hf).add (ih hg)
    rw [zero_add] at he
    apply he.congr'
    apply Eventually.of_forall
    intro k
    simp only [prod_insert hj,← Weights.mean_sub,← Weights.mean_add]
    apply congrArg (μ k.2).mean
    funext w
    simp only [g,err]
    ring


end Level

end Cells

end Subthree.Frob
