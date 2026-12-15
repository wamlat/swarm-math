import Subthree.RetentionDeviationFormula

/-! The normalized squared error is controlled by the raw error and the mass of null labels, with explicit coefficients. -/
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

lemma deviation_sq [Nonempty A] (H : HasMoments μ (joined y z)) (hs : Separated μ y z)
    (R : Coordinates (finiteSplit μ P i) (y i) (z i) (n i) δ) (a : P.Label)
    (hy : ∀ w, ‖y i w‖^2 ≤ b*√(n i:ℝ)) (hz : ∀ w, ‖z i w‖^2 ≤ C*(n i:ℝ))
    {w : W i → ℝ} (hw : ∀ v, |w v| ≤ 1) :
    ‖R.deviation A a w‖^2 ≤
      2*((1/√δ)^Fintype.card A)^2 *
        ‖discrepancy μ P (rowPower A (joined y z)) (reference A H hs) i w a‖^2 +
      2*(gaussianSize A (√(b/δ+C/δ)))^2 * rare μ P a := by
  rw [deviation_eq P H hs R a w]
  apply (norm_error_sum _ _).trans
  apply add_le_add
  · rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (R.amplify_norm A a _) 2)
      (by norm_num)
  unfold rare Sampling.hit
  split
  · rw [one_smul,mul_one,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((mul_le_of_le_one_left (norm_nonneg _) (signed_mean _ hw)).trans
        (R.moment_size A hy hz a)) _) (by norm_num)
  simp

end Subthree.Frob.Residual.Retain
