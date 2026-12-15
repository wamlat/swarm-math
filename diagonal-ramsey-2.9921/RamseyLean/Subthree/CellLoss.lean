import Subthree.CellLocalized

/-! A simultaneous estimate for a separate bounded multiplier in every cell of the coarse partition. -/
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

def loss (P : Level W) (μ : ∀ i, Weights (W i)) (F : Event W → G)
    (Ψ : Mask W → G) (f : P.Label → Mask W) :=
  ∑ a, ‖Ψ (restrict (P.event a) (f a)) - P.integral μ (f a) a • F (P.event a)‖^2 /
    prob μ (P.event a)

lemma loss_nn (P : Level W) (μ : ∀ i, Weights (W i)) (F : Event W → G)
    (Ψ : Mask W → G) (f : P.Label → Mask W) :
    0 ≤ P.loss μ F Ψ f := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (prob_nn _ _)

lemma local_cost (μ : ∀ i, Weights (W i)) (ht : ∀ i w, t (Q.tag i w) = P.tag i w)
    (F : Event W → G) {f : Mask W} (hf : ∀ᶠ i in U, ∀ w, |f.f i w| ≤ 1) (a : P.Label) :
    ‖Q.predict μ F (restrict (P.event a) f) - P.integral μ f a • F (P.event a)‖^2 /
      prob μ (P.event a) ≤ ∑ d, Q.integral μ (indicator (P.event a)) d *
        ‖F (Q.event d) - F (P.event (t d))‖^2 := by
  rcases (prob_nn μ (P.event a)).eq_or_lt with he|he
  · rw [← he,div_zero]
    exact sum_nonneg fun d _ => mul_nonneg (Q.integral_mark _ _ d) (sq_nonneg _)
  rw [div_le_iff₀' he,← predict_cut]
  exact local_difference μ ht F hf _

theorem Stable.loss_step (hs : Stable h F c) (hr : Q.Finer P)
    {f : P.Label → Mask W} (hf : ∀ a, ∀ᶠ i in U, ∀ w, |(f a).f i w| ≤ 1) :
    P.loss μ F (Q.predict μ F) f ≤ c^2 * (Q.energy h - P.energy h) := by
  obtain ⟨t,ht⟩ := hr
  apply (sum_le_sum (s := univ) fun a _ => local_cost μ ht F (hf a) a).trans
  rw [sum_comm]
  simp only [← sum_mul,integral_total]
  exact hs.change ht


end Level

end Cells

end Subthree.Frob
