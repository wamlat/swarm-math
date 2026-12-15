import Subthree.RecoveryCost

/-! Average the three separate errors with the actual finite cell probabilities. -/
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
variable [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
  {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}

def deltaLoss (P : Level W)
    (R : Coordinates (finiteSplit μ P i) (y i) (z i) (n i) δ) :=
  (finiteSplit μ P i).law.mean fun a => R.delta a ^ 2

theorem deltaLoss_bound (P : Level W)
    (R : Coordinates (finiteSplit μ P i) (y i) (z i) (n i) δ)
    (hb : 0 ≤ b) (hy : ∀ w, ‖y i w‖^2 ≤ b*√(n i:ℝ)) :
    deltaLoss P R ≤ (2+2*(b/δ)) * standardizedLoss P Unit R (fun _ _ => 1) +
      2 * standardizedLoss P (Option Bool) R (fun _ _ => 1) +
      standardizedLoss P Corners R (fun _ _ => 1) / 4 := by
  apply ((finiteSplit μ P i).law.mean_mono (R.delta_bound hb hy)).trans_eq
  simp only [Weights.mean_add,Weights.mean_scale,div_eq_mul_inv,Weights.mean_right,
    standardizedLoss]

end Subthree.Frob.Residual.Retain
