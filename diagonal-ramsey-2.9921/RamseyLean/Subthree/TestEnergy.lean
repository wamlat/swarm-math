import Subthree.TestEstimates

/-! The uniform displacement bound depends only on the amplitude and the common estimates. -/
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

variable {D}
namespace Estimates
variable (h : D.Estimates n t δ F ν v B)
include h

lemma npos : 0 < n := zero_lt_one.trans_le h.power
lemma tpos : 0 < t := zero_lt_one.trans_le h.level
lemma bpos : 0 < B := zero_lt_one.trans_le h.unit

lemma small (τ : ℝ) :
    D.smallTerms n τ F v ν ≤ (τ^2+1)*B*t⁻¹ := by
  exact (add_le_add (mul_le_mul_of_nonneg_left h.first (sq_nonneg τ)) h.second).trans_eq (by ring)

lemma shear (τ : ℝ) :
    ν.mean (fun j => ‖D.shearBlock n τ F (v j)‖^2) ≤ τ^2*B*t⁻¹*n := by
  apply ν.mean_le
  intro j
  apply (D.shear_bound h.cut τ (v j)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.size j) (inv_pos.mpr h.tpos).le) (sq_nonneg _)).trans_eq
  ring

lemma displacement_mean (τ : ℝ) :
    μ.mean (fun i => ν.mean fun j => D.displacement n τ F i (v j)) ≤
      ((2*τ^4+τ^2)*B*t⁻¹ + 2*τ^2*B*δ)*n := by
  have he := μ.mean_mono fun i => ν.mean_mono fun j => D.displacement_le n τ F i (v j)
  simp only [Weights.mean_add,Weights.mean_scale] at he
  have hu := le_mul_of_one_le_right (mul_nonneg (inv_pos.mpr h.tpos).le h.bpos.le) h.power
  apply he.trans
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h.second.trans hu) (by positivity : 0 ≤ 2*τ^4))
    (mul_le_mul_of_nonneg_left h.energy (by positivity : 0 ≤ 2*τ^2)))
    (mul_le_mul_of_nonneg_left (h.first.trans hu) (sq_nonneg _))).trans_eq
  ring


end Estimates

end Band

end Residual

end Subthree.Frob
