import Subthree.LikelihoodContrastOrder

/-! An averaged absolute discrepancy follows from the two one-sided polynomial majorants. -/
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
variable {L N S T' : Type} [Fintype L] [Fintype N] [Fintype S] [Fintype T']
  {a : A} {e : ℕ} {c : ℝ} {ds : S → ℕ} {es : T' → ℕ}
  {f : Vec (I ⊕ J) → Vec L} {g : Vec (I ⊕ J) → Vec N}
variable {q : ℕ}
variable {F₁ F₂ F₃ : A → V → Vec (I ⊕ J) → ℝ}
  {g₁ g₂ g₃ : A → V → ℝ} {w : A → W → ℝ}

lemma loss_sandwich (ν : Weights V)
    (hw : ∀ a i, w a i ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ ε)
    (hf : ∀ a v x, F₁ a v x ≤ F₂ a v x) (hg : ∀ a v x, -F₁ a v x ≤ F₃ a v x)
    (hs : ∀ a v, g₂ a v ≤ g₁ a v + ε) (ht : ∀ a v, g₃ a v ≤ -g₁ a v + ε) :
    U.loss ν w F₁ g₁ ≤ U.loss ν w F₂ g₂ + U.loss ν w F₃ g₃ + ε := by
  unfold loss
  rw [← Weights.mean_add,mean_shift]
  apply D.law.mean_mono
  intro a
  rw [← Weights.mean_add,mean_shift]
  apply ν.mean_mono
  intro v
  have hx := U.contrast_upper a (hw a) he (hf a v) (hs a v)
  have hy := U.contrast_upper a (hw a) he (hg a v) (ht a v)
  rw [contrast_negative] at hy
  have h₂ := le_abs_self (U.contrast a (w a) (F₂ a v) (g₂ a v))
  have h₃ := le_abs_self (U.contrast a (w a) (F₃ a v) (g₃ a v))
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (U.contrast a (w a) (F₂ a v) (g₂ a v)),
    abs_nonneg (U.contrast a (w a) (F₃ a v) (g₃ a v))]

end Coordinates

end Subthree.Frob.Residual.Retain
