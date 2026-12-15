import Subthree.RecoveryGenerator

/-! Finitely many rectangular generators suffice to control the action on a row operator in the generated subspace. -/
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

lemma orthogonal_error (E : Projector W) (x : Space (Mats W W)) :
    ‖x-E.right W x‖^2 = ⟪x,x-E.right W x⟫ := by
  have he := E.right_self x (E.right W x)
  rw [E.right_idem,real_inner_self_eq_norm_sq] at he
  rw [norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq,← he]
  ring

theorem finite_recovery (hd : D.elem ∈ Generator.generated G) (he : 0 < ε) :
    ∃ s : Finset ↥G, ∀ E : Projector W, Generator.Recovers E s →
      ‖D.elem - E.right W D.elem‖ ≤ ε := by
  let c := 2*‖D.elem‖+1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨s,hs⟩ := Generator.finite_approx hd (by positivity : 0 < ε^2/c)
  refine ⟨s,fun E h => ?_⟩
  apply le_of_sq_le_sq _ he.le
  rw [orthogonal_error]
  apply (hs E h D).trans
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : 2*‖D.elem‖ ≤ c)
    (by positivity : 0 ≤ ε^2/c)).trans_eq (div_mul_cancel₀ _ hc.ne')

end Subthree.Frob.Residual.Retain
