import Subthree.LikelihoodMonomial

/-! Any linear expectation with the Gaussian tensor moments gives exactly the model predictions on homogeneous observables. -/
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

def Matches (a : A) (E : (Vec (I ⊕ J) → ℝ) →ₗ[ℝ] ℝ) :=
  ∀ d : ℕ, ∀ X : Vec (Fin d → I ⊕ J),
    E (fun w => ⟪pureWord d w,X⟫) = U.prediction a X

omit [Fintype V] in
lemma Matches.models {a : A} {E : (Vec (I ⊕ J) → ℝ) →ₗ[ℝ] ℝ}
    (h : U.Matches a E) {f : V → Vec (I ⊕ J) → ℝ}
    (hf : Observable x T m d p q b f) :
    U.Models a x T d p q b f (fun v => E (f v)) := by
  obtain ⟨Y,hY⟩ := hf
  refine ⟨Y,hY,?_⟩
  intro v
  have he : f v = fun w => ⟪pureWord d w,Y v⟫ := funext (hY.2 v)
  exact (congrArg E he).trans (h _ _)

lemma contrast_sub (a : A) (w : W → ℝ) (f g : Vec (I ⊕ J) → ℝ) (c d : ℝ) :
    U.contrast a w (f-g) (c-d) = U.contrast a w f c - U.contrast a w g d := by
  simp only [contrast,Pi.sub_apply,mul_sub,Weights.mean_sub]
  ring


end Coordinates

end Subthree.Frob.Residual.Retain
