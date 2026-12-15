import Subthree.WeightEntropy

/-! Sufficient numerical conditions on the step size, power, cutoff, and upper endpoint of the band. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

def tailBudget := 2 * exp 1

def interpolationScale (τ B : ℝ) :=
  1+(tailBudget+exp 1)+Estimates.displacementCost τ B

lemma scale_positive (τ B : ℝ) : 0 < interpolationScale τ B := by
  unfold interpolationScale Estimates.displacementCost tailBudget
  positivity

structure Parameters (n t δ B τ ε γ : ℝ) : Prop where
  amplitude : 1 ≤ τ
  step : 0 < ε
  tail : 4*ε ≤ γ
  taylor : ε*(9*(tailBudget+exp 1)+tailBudget) ≤ γ^2
  large : 1+(1+(1+(tailBudget+exp 1))) ≤ ε*n
  small : (τ^2+1)*B*t⁻¹ ≤ 1
  shear : τ^2*B*t⁻¹ ≤ ε
  displacement : interpolationScale τ B * ((2*τ^4+τ^2)*B*t⁻¹ + 2*τ^2*B*δ) ≤ 1
  linear : τ*B ≤ √t

lemma Parameters.weaken (h : Parameters n t δ B τ ε γ) (hb : 0 ≤ B) {n' t' δ' : ℝ}
    (hn : n ≤ n') (ht : t ≤ t') (hp : 0 < t) (hd : δ' ≤ δ) :
    Parameters n' t' δ' B τ ε γ := by
  have hi : t'⁻¹ ≤ t⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hp ht
  refine ⟨h.amplitude,h.step,h.tail,h.taylor,
    h.large.trans (mul_le_mul_of_nonneg_left hn h.step.le),?_,?_,?_,
    h.linear.trans (Real.sqrt_le_sqrt ht)⟩
  · exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans h.small
  · exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans h.shear
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity))
    (mul_le_mul_of_nonneg_left hd (by positivity))) (scale_positive _ _).le).trans h.displacement


end Band

end Residual

end Subthree.Frob
