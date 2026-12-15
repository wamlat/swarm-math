import Subthree.CellIntegrals

/-! Restricted coefficients are bounded by intersection probabilities. Summing the probabilities restores each marginal. -/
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

lemma integral_cut (P : Level W) (μ : ∀ i, Weights (W i)) (E : Event W)
    {f : Mask W} (hf : ∀ᶠ i in U, ∀ w, |f.f i w| ≤ 1) (a : P.Label) :
    |P.integral μ (restrict E f) a| ≤ P.integral μ (indicator E) a := by
  apply le_of_tendsto_of_tendsto (mean_lim μ (restrict (P.event a) (restrict E f))).abs
    (mean_lim μ (restrict (P.event a) (indicator E)))
  filter_upwards [hf] with i hi
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro w _
  simp only [restrict,indicator,abs_mul,abs_of_nonneg ((μ i).nonneg w),
    abs_of_nonneg (mark_nn _ i w)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (mark_nn E i w) (hi w)) (mark_nn _ _ _)) ((μ i).nonneg _)

lemma integral_swap (P : Level W) (Q : Level W) (μ : ∀ i, Weights (W i))
    (a : P.Label) (b : Q.Label) :
    P.integral μ (indicator (Q.event b)) a = Q.integral μ (indicator (P.event a)) b := by
  apply congrArg (mean μ)
  simp only [restrict,indicator,mul_comm]

lemma integral_total (P : Level W) (Q : Level W) (μ : ∀ i, Weights (W i)) (b : Q.Label) :
    ∑ a, Q.integral μ (indicator (P.event a)) b = (Q.law μ).mass b := by
  simp_rw [← integral_swap P Q]
  exact P.integral_sum μ _

lemma lift_integral (μ : ∀ i, Weights (W i)) (ht : ∀ i w, t (Q.tag i w) = P.tag i w)
    (f : Mask W) (g : P.Label → ℝ) :
    ∑ b, Q.integral μ f b * g (t b) = ∑ a, P.integral μ f a * g a := by
  have he := Q.weighted_lim μ f (fun b => g (t b))
  simp_rw [ht] at he
  exact tendsto_nhds_unique he (P.weighted_lim μ f g)


end Level

end Cells

end Subthree.Frob
