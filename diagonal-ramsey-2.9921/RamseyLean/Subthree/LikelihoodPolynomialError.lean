import Subthree.RunStandardMeasurement

/-! Uniform linear combinations of finitely many graph and reference observables. -/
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

variable {S : Type} [Fintype S]

omit [DecidableEq W] in
lemma mean_finite (μ : Weights W) (f : S → W → ℝ) :
    μ.mean (fun w => ∑ s, f s w) = ∑ s, μ.mean (f s) := by
  unfold Weights.mean
  simp only [mul_sum]
  rw [sum_comm]

lemma contrast_sum (a : A) (w : W → ℝ) (c : S → ℝ)
    (f : S → Vec (I ⊕ J) → ℝ) (g : S → ℝ) :
    U.contrast a w (fun y => ∑ s, c s * f s y) (∑ s, c s * g s) =
      ∑ s, c s * U.contrast a w (f s) (g s) := by
  simp only [contrast,mul_sum,mul_left_comm (w _) (c _),mean_finite,
    Weights.mean_scale,mul_sub,sum_sub_distrib,mul_left_comm ((D.part a).mean w) (c _)]

lemma polynomial_bound (ν : Weights V) (w : A → W → ℝ) (c : S → A → V → ℝ)
    (f : S → A → V → Vec (I ⊕ J) → ℝ) (g : S → A → V → ℝ)
    (hc : ∀ s a v, |c s a v| ≤ C) :
    U.loss ν w (fun a v y => ∑ s, c s a v * f s a v y) (fun a v => ∑ s, c s a v * g s a v)
      ≤ ∑ s, C * U.loss ν w (f s) (g s) := by
  unfold loss
  apply le_trans (b := D.law.mean fun a => ν.mean fun v =>
      ∑ s, C * |U.contrast a (w a) (f s a v) (g s a v)|)
  · apply D.law.mean_mono
    intro a
    apply ν.mean_mono
    intro v
    rw [contrast_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro s _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hc s a v) (abs_nonneg _)
  simp only [mean_finite,Weights.mean_scale,le_refl]


end Coordinates

end Subthree.Frob.Residual.Retain
