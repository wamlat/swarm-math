import Subthree.RetentionNullMass

/-! A uniform identity for the normalized error. The only correction is the predicted term on null labels. -/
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

theorem deviation_eq [Nonempty A] (H : HasMoments μ (joined y z)) (hs : Separated μ y z)
    (R : Coordinates (finiteSplit μ P i) (y i) (z i) (n i) δ) (a : P.Label) (w : W i → ℝ) :
    R.deviation A a w = amplify A (R.change a) *
        discrepancy μ P (rowPower A (joined y z)) (reference A H hs) i w a -
      rare μ P a • ((condition μ (P.event a) i).mean w • R.modelMoment A a) := by
  rw [discrepancy,reference_val,independentCov,rare]
  by_cases he : 0 < prob μ (P.event a)
  · rw [ite_eq_left he,Sampling.hit_zero (not_not.mpr he),zero_smul,sub_zero]
    exact (R.amplify_discrepancy A a w).symm
  rw [ite_eq_right he,null_model,smul_zero,sub_zero,Sampling.hit_one he,one_smul]
  rw [Coordinates.deviation,← R.change_moment]
  rfl

end Subthree.Frob.Residual.Retain
