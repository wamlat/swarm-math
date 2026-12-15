import Subthree.LikelihoodEmpty

/-! Control the mean deviation of every order, including zero, against tests that may depend on the cell. -/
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
variable {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}
variable [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
variable {d : ℕ}

theorem mean_deviation
    (h : ∀ A : Type, ∀ [Fintype A] [DecidableEq A] [Nonempty A], Standard A μ y z n δ L)
    (d : ℕ) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ᶠ i in U,
      ∀ (B : Coordinates (finiteSplit μ (L l) i) (y i) (z i) (n i) δ)
        (w : (L l).Label → W i → ℝ), (∀ a v, |w a v| ≤ 1) →
      (finiteSplit μ (L l) i).law.mean (fun a => ‖B.deviation (Fin d) a (w a)‖) ≤ ε := by
  rcases d with _|d
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ B w _ => by
      simp only [Coordinates.deviation,Coordinates.modelMoment,empty_deviation,norm_zero,
        Weights.mean_const,he.le]
  filter_upwards [h (Fin (d+1)) (ε^2) (by positivity)] with l hl
  filter_upwards [hl] with i hi B w hw
  exact le_of_sq_le_sq ((Mixed.sq_mean _ _).trans (hi B w hw).le) he.le

end Subthree.Frob.Residual.Retain
