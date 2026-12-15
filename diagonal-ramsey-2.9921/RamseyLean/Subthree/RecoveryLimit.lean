import Subthree.RecoveryFiniteTest

/-! Identify perfect recovery and the remaining norm through ultralimits of the finite actions. -/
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
variable {D : RowOp W n} {G : Set (Generator W I n)} {E : Projector W} {T : Generator W I n}

lemma fixes_of_small (T : Generator W I n) (E : Projector W)
    {e : ℕ → ℝ} (ht : Tendsto e U (𝓝 0))
    (h : ∀ᶠ i in U, ‖E.P i * T.vector.val i - T.vector.val i‖^2 ≤ e i) :
    E.left I T.elem = T.elem := by
  rw [Generator.elem,Projector.left,Maps.lift_image,Ultra.image_eq]
  have he := squeeze_zero' (Eventually.of_forall fun i =>
    sq_nonneg ‖E.P i * T.vector.val i - T.vector.val i‖) h ht
  simp only [dist_eq_norm]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using! he.sqrt

lemma right_limit (D : RowOp W n) (E : Projector W) :
    Tendsto (fun i => ‖D.rep.val i - D.rep.val i * E.P i‖) U
      (𝓝 ‖D.elem-E.right W D.elem‖) := by
  rw [RowOp.elem,Projector.right,Maps.lift_image]
  simpa only [dist_eq_norm] using!
    image_dist D.rep ((E.action.right W).sectionMap D.rep)

end Subthree.Frob.Residual.Retain
