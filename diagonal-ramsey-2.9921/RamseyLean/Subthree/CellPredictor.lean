import Subthree.CellRestriction

/-! Finite vector predictions and a Cauchy–Schwarz estimate with an arbitrary nonnegative envelope. -/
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

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {t : Q.Label → P.Label} {h : HasMoments μ x} {p : ℕ → Level W} {F : Event W → G}

def predict (P : Level W) (μ : ∀ i, Weights (W i)) (F : Event W → G) (f : Mask W) : G :=
  ∑ a, P.integral μ f a • F (P.event a)

lemma predict_difference (μ : ∀ i, Weights (W i)) (ht : ∀ i w, t (Q.tag i w) = P.tag i w)
    (F : Event W → G) (f : Mask W) :
    Q.predict μ F f - P.predict μ F f =
      ∑ d, Q.integral μ f d • (F (Q.event d) - F (P.event (t d))) := by
  have he : P.predict μ F f = ∑ d, Q.integral μ f d • F (P.event (t d)) := by
    apply ext_inner_left ℝ
    intro v
    simp only [predict,inner_sum,real_inner_smul_right]
    exact (lift_integral μ ht f (fun a => ⟪v,F (P.event a)⟫)).symm
  rw [he,predict,← sum_sub_distrib]
  simp only [smul_sub]

omit [DecidableEq A] in
lemma predict_cs {m g : A → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hg : ∀ i, |g i| ≤ M * m i) (v : A → G) :
    ‖∑ i, g i • v i‖^2 ≤ (∑ i, m i) * ∑ i, m i * (M^2 * ‖v i‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => hm i
  · exact fun i _ => mul_nonneg (hm i) (by positivity)
  intro i _
  rw [norm_smul,Real.norm_eq_abs,mul_pow]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hg i) 2) (sq_nonneg _)).trans_eq
  ring


end Level

end Cells

end Subthree.Frob
