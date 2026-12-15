import Subthree.CellRefinements

/-! A scalar test chosen using a finer observation is controlled by the remaining covariance energy. -/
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

variable {t : Q.Label → P.Label}

lemma residual_lim (h : HasMoments μ x) (ht : ∀ i w, t (Q.tag i w) = P.tag i w)
    (z : Q.Label → Seq (Cols I)) :
    Tendsto (fun i => (μ i).mean fun w =>
      ⟪(z (Q.tag i w)).val i,x i w⟫ - ⟪Ultra.image (z (Q.tag i w)),P.value h (P.tag i w)⟫)
      U (𝓝 ((Q.law μ).mean fun a =>
        ⟪Ultra.image (z a),Q.value h a - P.value h (t a)⟫)) := by
  have he := (Q.vector_lim h z).sub
    (Q.law_lim μ fun a => ⟪Ultra.image (z a),P.value h (t a)⟫)
  simp only [inner_sub_right,Weights.mean_sub,ht] at he ⊢
  exact he

lemma residual_sq (h : HasMoments μ x) (ht : ∀ i w, t (Q.tag i w) = P.tag i w)
    (z : Q.Label → Seq (Cols I)) (hz : ∀ a, ‖Ultra.image (z a)‖ ≤ M) :
    ((Q.law μ).mean fun a => ⟪Ultra.image (z a),Q.value h a - P.value h (t a)⟫)^2 ≤
      M^2 * (Q.energy h - P.energy h) := by
  rw [← gain h ht,← (Q.law μ).mean_const (M^2)]
  apply mean_dominated _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  intro a
  rw [← mul_pow,← sq_abs,norm_sub_rev]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hz a) (norm_nonneg _))


end Level

end Cells

end Subthree.Frob
