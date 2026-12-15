import Subthree.RetentionSplit

/-! The squared matrix test against a common column operator is the average of its conditional squared tests. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

lemma right_norm (μ : Weights W) (ν : Weights V) (f : W → V → ℝ) (D : Matrix V I ℝ) :
    ‖encode μ ν f * D‖^2 =
      μ.mean fun w => ∑ i, (∑ y, √(ν.mass y) * f w y * D y i)^2 := by
  have ha (w i) : (encode μ ν f * D) w i =
      √(μ.mass w) * ∑ y, √(ν.mass y) * f w y * D y i := by
    simp only [Matrix.mul_apply,encode,Matrix.of_apply,mul_sum,mul_assoc]
  simp only [norm_square,ha,mul_pow,Real.sq_sqrt (μ.nonneg _),Weights.mean]
  simp only [mul_sum]

lemma Split.norm (P : Split μ A) (ν : Weights V) (f : A → W → V → ℝ) (D : Matrix V I ℝ) :
    ‖encode μ ν (fun w => f (P.tag w) w) * D‖^2 =
      P.law.mean fun a => ‖encode (P.part a) ν (f a) * D‖^2 := by
  simp only [right_norm]
  exact P.total (fun a w => ∑ i, (∑ y, √(ν.mass y) * f a w y * D y i)^2)

theorem Split.top (P : Split μ A) {f : A → W → V → ℝ} {e : A → ℝ}
    (h : ∀ a, Top (encode (P.part a) ν (f a)) r (e a)) :
    Top (encode μ ν (fun w => f (P.tag w) w)) r (P.law.mean e) := by
  apply Top.of_right
  intro _ _ D hd hn
  rw [P.norm ν f D]
  exact P.law.mean_mono fun a => Top.right (h a) D hd hn

end Subthree.Frob.Residual.Retain
