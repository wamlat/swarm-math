import Subthree.LikelihoodExpectation

/-! Mean absolute prediction error against row tests is subadditive under subtraction of observables. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)
variable [DecidableEq W] [DecidableEq I] [DecidableEq J]
variable {m k l : ℕ} {D : Split μ A}
namespace Coordinates
variable (U : Coordinates D y z m δ)
variable {d p q : ℕ}
  {x : V → Vec J} {T : V → Vec (I × I)} {Y : V → Vec (Fin d → I ⊕ J)}
open FactorTerm

def weightedError (ν : Weights V) (w : A → W → ℝ)
    (E : A → (Vec (I ⊕ J) → ℝ) →ₗ[ℝ] ℝ) (f : A → V → Vec (I ⊕ J) → ℝ) :=
  U.loss ν w f (fun a v => E a (f a v))

theorem weighted_sub (ν : Weights V) (w : A → W → ℝ)
    (E : A → (Vec (I ⊕ J) → ℝ) →ₗ[ℝ] ℝ) (f g : A → V → Vec (I ⊕ J) → ℝ) :
    U.weightedError ν w E (f-g) ≤ U.weightedError ν w E f + U.weightedError ν w E g := by
  unfold weightedError loss
  rw [← Weights.mean_add]
  apply D.law.mean_mono
  intro a
  rw [← Weights.mean_add]
  apply ν.mean_mono
  intro v
  simp only [Pi.sub_apply,map_sub,contrast_sub]
  exact abs_sub _ _


end Coordinates

end Subthree.Frob.Residual.Retain
