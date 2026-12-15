import Subthree.NormalizedBand

/-! Uniform error estimate for the normalized test on the original probability spaces. -/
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

lemma test_error (h : D.Tails n τ F ν v H γ C) (he : 0 ≤ ε) (hb : 2*ε ≤ γ) :
    μ.mean (fun i => ν.mean fun j => |D.test n τ ε F v H ν i j - 1 - ε*(2*τ*H i j)|) ≤
      ε*D.smallTerms n τ F v ν + (ε/γ)^2*(9*(C+exp 1)+C) := by
  apply (normalized_error (X := fun i j => 2*τ*H i j)
    (P := fun i j => τ^2*D.p n F i (v j)) (Q := fun i j => D.p₂ n F i (v j))
    h.rate he hb μ ν
    (fun i j => mul_nonneg (sq_nonneg _) (D.p_nn n F i (v j)))
    (fun i j => sq_nonneg _) (fun _ _ => rfl)).trans
  simp only [Weights.mean_scale,smallTerms]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left h.full (by norm_num)) h.linear

lemma small_bound (h : D.Cut n t F) (hp : Prior μ x n d b a C)
    (hv : ∀ y, ‖v y‖^2 ≤ K₁*n) (ν : Weights V) (τ : ℝ) :
    D.smallTerms n τ F v ν ≤ t⁻¹ *
      (τ^2*(b*K₁) + b*√D.mass*√(gramMoment ν v 4)) := by
  apply (add_le_add (mul_le_mul_of_nonneg_left (D.p_bound h hp hv ν) (sq_nonneg τ))
    (D.second_bound h hp ν v)).trans_eq
  ring


end Band

end Residual

end Subthree.Frob
