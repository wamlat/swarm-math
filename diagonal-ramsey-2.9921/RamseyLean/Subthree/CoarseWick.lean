import Subthree.CoarseUniform

/-! Gaussian prediction transfers the uniform covariance bound to arbitrary positive orders on all events. -/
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

lemma candidate_bound (A : Type) [Fintype A] [DecidableEq A]
    (hu : Uniform (h.rows Bool) M) (T : Event W) :
    ‖Ultra.image (candidate A h T)‖ ≤ gaussianSize A M := by
  rw [candidate,sumPairs_image]
  apply (norm_sum_le _ _).trans
  have he : ‖Ultra.image (Wick.cov h T)‖ ≤ M := by
    rw [Wick.cov,cellSeq_image]
    exact hu T
  apply le_trans (sum_le_sum fun m _ =>
    (repeat_norm (enumeration m) (Wick.cov h T)).le.trans
      (pow_le_pow_left₀ (norm_nonneg _) he _))
  rw [sum_const,card_univ,nsmul_eq_mul,gaussianSize]

theorem all_uniform (h : HasMoments μ x) (hd : Diffuse μ x) (hg : Growth μ x 1)
    (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    ∃ B : ℝ, 0 ≤ B ∧ Uniform (h.rows A) B := by
  obtain ⟨b,hb,hu⟩ := growth_uniform h hd hg
  obtain ⟨_,_,hp⟩ := subgaussian h hd hg (⟨Unit,fun _ _ => ()⟩ : Level W)
  exact ⟨gaussianSize A b,by unfold gaussianSize; positivity,
    predicted_uniform (hp.predict A) (candidate_bound A hu)⟩

end Subthree.Frob.Residual.Retain
