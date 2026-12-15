import Subthree.RunPolynomialCut

/-! The abstract split at a finite graph index uses the exact conditional laws of the Gaussian moment partitions. -/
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

def finiteSplit (μ : ∀ i, Weights (W i)) (P : Level W) (i : ℕ) : Split (μ i) P.Label :=
  splitOf (μ i) (P.tag i) (fun a => condition μ (P.event a) i) (by
    intro a
    have he : (fun w => Sampling.hit (P.tag i w = a)) = mark (P.event a) i := by
      funext w
      simp [Sampling.hit,mark,Level.event]; split <;> simp_all
    rw [he]
    exact condition_density μ (P.event a) i)

def discrepancy (μ : ∀ i, Weights (W i)) (P : Level W) (x : ∀ i, W i → Vec (K i))
    (Z : Event W → Seq (Cols K)) (i : ℕ) (w : W i → ℝ) (a : P.Label) :=
  moment (condition μ (P.event a) i) (x i) w -
    (condition μ (P.event a) i).mean w • (Z (P.event a)).val i

lemma finite_loss (μ : ∀ i, Weights (W i)) (P : Level W) (x : ∀ i, W i → Vec (K i))
    (Z : Event W → Seq (Cols K)) (i : ℕ) (w : W i → ℝ) :
    (finiteSplit μ P i).law.mean (fun a => ‖discrepancy μ P x Z i w a‖^2) =
      P.graphLoss μ x Z i (fun _ => w) := by
  have he (a : P.Label) : (fun w => Sampling.hit (P.tag i w = a)) = mark (P.event a) i := by
    funext v
    simp [Sampling.hit,mark,Level.event]; split <;> simp_all
  unfold Level.graphLoss
  apply sum_congr rfl
  intro a _
  change (μ i).mean (fun w => Sampling.hit (P.tag i w = a)) * _ = _
  rw [he]
  rfl

lemma accurate_mean (ha : Level.Accurate μ x L Z) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ᶠ i in U, ∀ w : W i → ℝ, (∀ v, |w v| ≤ 1) →
      (finiteSplit μ (L l) i).law.mean (fun a => ‖discrepancy μ (L l) x Z i w a‖) ≤ ε := by
  filter_upwards [ha (ε^2) (by positivity)] with l hl
  filter_upwards [hl] with i hi w hw
  apply le_of_sq_le_sq _ he.le
  apply (Mixed.sq_mean _ _).trans
  rw [finite_loss]
  exact (hi (fun _ => w) (fun _ => hw)).le

end Subthree.Frob.Residual.Retain
