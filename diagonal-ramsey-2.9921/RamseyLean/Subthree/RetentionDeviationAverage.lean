import Subthree.RetentionDeviationBound

/-! Sum the estimates with their actual cell weights, allowing the test to vary from cell to cell. -/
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
open Localize (stacked stacked_kernel)
open Ent.Normal (pairVec pair_inner pair_norm)
variable {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}
open Wick
variable {H : HasMoments μ (joined y z)} {A : Type} [Fintype A] [DecidableEq A]
variable [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
variable {hs : Separated μ y z} (P : Level W)

def standardizedLoss (A : Type) [Fintype A] [DecidableEq A]
    (R : Coordinates (finiteSplit μ P i) (y i) (z i) (n i) δ) (w : P.Label → W i → ℝ) :=
  (finiteSplit μ P i).law.mean fun a => ‖R.deviation A a (w a)‖^2

theorem standardized_bound [Nonempty A] (H : HasMoments μ (joined y z)) (hs : Separated μ y z)
    (R : Coordinates (finiteSplit μ P i) (y i) (z i) (n i) δ)
    (hy : ∀ w, ‖y i w‖^2 ≤ b*√(n i:ℝ)) (hz : ∀ w, ‖z i w‖^2 ≤ C*(n i:ℝ))
    {w : P.Label → W i → ℝ} (hw : ∀ a v, |w a v| ≤ 1) :
    standardizedLoss P A R w ≤
      2*((1/√δ)^Fintype.card A)^2 *
        P.graphLoss μ (rowPower A (joined y z)) (reference A H hs) i w +
      2*(gaussianSize A (√(b/δ+C/δ)))^2 * (finiteSplit μ P i).law.mean (rare μ P) := by
  apply ((finiteSplit μ P i).law.mean_mono
    (fun a => deviation_sq (A := A) P H hs R a hy hz (hw a))).trans_eq
  rw [Weights.mean_add,Weights.mean_scale,Weights.mean_scale]
  congr 2

end Subthree.Frob.Residual.Retain
