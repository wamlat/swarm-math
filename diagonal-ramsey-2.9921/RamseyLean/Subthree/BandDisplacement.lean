import Subthree.DisplacementBudget

/-! Separate the squared displacement into the two trace controlled terms and a fourth moment. -/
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

lemma p_second (h : D.Cut n t F) (ht : 1 ≤ t) (ν : Weights V) (v : V → Vec I) :
    μ.mean (fun i => ν.mean fun j => D.p n F i (v j) ^ 2) ≤
      1+√(gramMoment μ x 8)*√(gramMoment ν v 8) := by
  have hs (z : ℝ) : z^2 ≤ 1+z^4 := by nlinarith only [sq_nonneg (z^2-1),sq_nonneg (z^2)]
  have he := μ.mean_mono fun i => ν.mean_mono fun j => hs (D.p n F i (v j))
  simp only [Weights.mean_add,Weights.mean_const] at he
  exact he.trans (add_le_add le_rfl (D.p_fourth h ht ν v))

lemma displacement_square (n τ : ℝ) (F : Matrix I I ℝ) (ν : Weights V) (v : V → Vec I) :
    μ.mean (fun i => ν.mean fun j => D.displacement n τ F i (v j)^2) ≤
      3*((2*τ^4)^2*μ.mean (fun i => ν.mean fun j => D.p₂ n F i (v j)^2) +
      (2*τ^2)^2*μ.mean (fun i => ν.mean fun j => D.energy n F i (v j)^2) +
      (τ^2)^2*μ.mean (fun i => ν.mean fun j => D.p n F i (v j)^2)) := by
  have he := μ.mean_mono fun i => ν.mean_mono fun j =>
    square_sum_three (sq_nonneg _) (D.displacement_le n τ F i (v j))
  simpa only [displacement,mul_pow,Weights.mean_add,Weights.mean_scale] using he

end Band

end Residual

end Subthree.Frob
