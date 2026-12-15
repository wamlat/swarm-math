import Subthree.CellFactorTest

/-! Integrating a row multiplier on each label. Finite additivity also holds on cells of zero limiting probability. -/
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

def integral (P : Level W) (μ : ∀ i, Weights (W i)) (f : Mask W) (a : P.Label) :=
  mean μ (restrict (P.event a) f)

lemma integral_sum (P : Level W) (μ : ∀ i, Weights (W i)) (f : Mask W) :
    ∑ a, P.integral μ f a = mean μ f := by
  have he := P.weighted_lim μ f (fun _ => 1)
  simp only [mul_one] at he
  exact tendsto_nhds_unique he (mean_lim μ f)

lemma integral_mark (P : Level W) (μ : ∀ i, Weights (W i)) (E : Event W) (a : P.Label) :
    0 ≤ P.integral μ (indicator E) a :=
  ge_of_tendsto' (mean_lim μ _) (fun i => (μ i).mean_nonneg fun w =>
    mul_nonneg (mark_nn _ i w) (mark_nn _ i w))

lemma integral_bound (P : Level W) (μ : ∀ i, Weights (W i)) {f : Mask W}
    (hf : ∀ᶠ i in U, ∀ w, |f.f i w| ≤ M) (a : P.Label) :
    |P.integral μ f a| ≤ M * (P.law μ).mass a := by
  apply le_of_tendsto_of_tendsto (mean_lim μ (restrict (P.event a) f)).abs
    ((prob_lim μ (P.event a)).const_mul M)
  filter_upwards [hf] with i hi
  rw [← Weights.mean_scale,abs_le]
  constructor
  · rw [← show (μ i).mean (fun w => -(M * mark (P.event a) i w)) =
        -(μ i).mean (fun w => M * mark (P.event a) i w) by simp [Weights.mean]]
    apply (μ i).mean_mono
    intro w
    rw [mul_comm M,← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hi w)).1 (mark_nn _ i _)
  apply (μ i).mean_mono
  intro w
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (abs_le.mp (hi w)).2 (mark_nn _ i _)


end Level

end Cells

end Subthree.Frob
