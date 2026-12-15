import Subthree.CellPrediction

/-! Interpolation with the fourth moment promotes the scalar prediction estimate to mean square. -/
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
theorem Exhausts.square_small (z : Seq (Cols I)) :
    Tendsto (fun k : ℕ × ℕ => (μ k.2).mean fun w => (p k.1).err h z k.2 w ^ 2)
      successive (𝓝 0) := by
  have hi := ((h.evaluation z 2).converges.comp graph_index).add_const ((‖Ultra.image z‖ * M)^4)
  have he := (hp.absolute_small z).mul ((hi.const_mul 8).const_add 1)
  rw [zero_mul] at he
  apply squeeze_sq he
  apply Eventually.of_forall
  intro k
  have hs := sign_control (μ k.2) ((p k.1).err h z k.2)
  simp only [Observe.sign_abs] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (fourth_bound hu (p k.1) z k.2) _)
    ((μ k.2).mean_nonneg fun _ => abs_nonneg _))

include hp hu in
theorem Exhausts.mixed_small (z : Seq (Cols I)) (y : Seq (Cols J))
    {v : ∀ i, W i → Vec (J i)} (hv : HasMoments μ v)
    {f : ∀ _ : ℕ, ∀ i, W i → ℝ} (hf : ∀ᶠ k : ℕ × ℕ in successive,
      ∀ w, |f k.1 k.2 w| ≤ a) :
    Tendsto (fun k : ℕ × ℕ => (μ k.2).mean fun w =>
      f k.1 k.2 w * ((p k.1).err h z k.2 w * ⟪y.val k.2,v k.2 w⟫)) successive (𝓝 0) := by
  have he := ((hp.square_small hu z).const_mul (a^2)).mul
    ((hv.second_limit y).comp graph_index)
  rw [mul_zero,zero_mul] at he
  apply squeeze_sq he
  filter_upwards [hf] with k hk
  exact masked_cs (μ k.2) _ _ _ hk


end Level

end Cells

end Subthree.Frob
