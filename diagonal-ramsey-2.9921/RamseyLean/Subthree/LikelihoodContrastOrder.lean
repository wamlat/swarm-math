import Subthree.LikelihoodMajorant

/-! Comparison by upper and lower test functions under any nonnegative row weight of size at most one. -/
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

lemma contrast_upper {w : W → ℝ} {f g : Vec (I ⊕ J) → ℝ} {s t : ℝ}
    (a : A) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ ε)
    (hf : ∀ x, f x ≤ g x) (hs : t ≤ s + ε) :
    U.contrast a w f s ≤ U.contrast a w g t + ε := by
  have h₁ := (D.part a).mean_nonneg (fun i => (hw i).1)
  have h₂ := (D.part a).mean_le (fun i => (hw i).2)
  have h₃ := mul_le_mul_of_nonneg_left hs h₁
  have h₄ := mul_le_of_le_one_left he h₂
  have hl := (D.part a).mean_mono (fun i =>
    mul_le_mul_of_nonneg_left (hf (U.normalized a i)) (hw i).1)
  unfold contrast
  linarith only [h₃,h₄,hl]

lemma contrast_negative (a : A) (w : W → ℝ) (f : Vec (I ⊕ J) → ℝ) (s : ℝ) :
    U.contrast a w (fun x => -f x) (-s) = -U.contrast a w f s := by
  simp only [contrast,mul_neg,Weights.mean,Finset.sum_neg_distrib]
  ring

end Coordinates

end Subthree.Frob.Residual.Retain
