import Subthree.LikelihoodRoot

/-! The measure of the reference sample realizes the model predictions and integrates every homogeneous observable. -/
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
open MeasureTheory Regular

lemma reference_word (a : A) (Z : Vec (Fin d → I ⊕ J)) :
    Integrable (fun w => ⟪pureWord d (U.referenceSample a w),Z⟫) (Frame.stdLaw (I ⊕ J)) ∧
    (∫ w, ⟪pureWord d (U.referenceSample a w),Z⟫ ∂Frame.stdLaw (I ⊕ J)) =
      U.prediction a Z := by
  have h := transformed_word (U.referenceRoot a) Z
  rw [U.reference_covariance] at h
  exact h

theorem reference_law :
    ∃ E : A → (Vec (I ⊕ J) → ℝ) →ₗ[ℝ] ℝ, (∀ a, U.Matches a (E a)) ∧
      ∀ a, Integrates (Frame.stdLaw (I ⊕ J)) (U.referenceSample a) (E a) := by
  choose E h using fun a => extend_integral (Frame.stdLaw (I ⊕ J)) (U.referenceSample a)
  exact ⟨E,fun a _ Z =>
    (h a _ (U.reference_word a Z).1).trans (U.reference_word a Z).2,h⟩

omit [Fintype V] in
lemma observable_integrable (a : A) {f : V → Vec (I ⊕ J) → ℝ} (v : V)
    (h : Observable x T m d p q b f) :
    Integrable (fun w => f v (U.referenceSample a w)) (Frame.stdLaw (I ⊕ J)) := by
  obtain ⟨Y,hy⟩ := h
  simp only [hy.2]
  exact (U.reference_word a (Y v)).1


end Coordinates

end Subthree.Frob.Residual.Retain
