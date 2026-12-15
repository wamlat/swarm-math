import Subthree.BandShear

/-! Mean energies of the row pair and column block, and pointwise displacement cost. -/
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

lemma point_bound (hp : Prior μ x n d b a C) :
    μ.mean (fun w => ‖D.point n w‖^2) ≤ n*(d+D.mass) := by
  simp only [point,pair_norm,Weights.mean_add,D.e_mean hp.power.le]
  exact (add_le_add (μ.mean_le hp.size) le_rfl).trans_eq (by ring)

lemma shear_bound (h : D.Cut n t F) (τ : ℝ) (v : Vec I) :
    ‖D.shearBlock n τ F v‖^2 ≤ τ^2*(t⁻¹*‖v‖^2) := by
  rw [shearBlock,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact action_bound (D.scaled_symm h) h.scaled_op v

def displacement (n τ : ℝ) (F : Matrix I I ℝ) (w : W) (v : Vec I) :=
  ‖tilt (D.shearBlock n τ F v) * D.point n w‖^2

lemma displacement_le (n τ : ℝ) (F : Matrix I I ℝ) (w : W) (v : Vec I) :
    D.displacement n τ F w v ≤
      2*τ^4*D.p₂ n F w v + 2*τ^2*D.energy n F w v + τ^2*D.p n F w v := by
  rw [displacement,point,tilt_mul,pair_norm,D.p_eq]
  apply (add_le_add (norm_pair _ _) le_rfl).trans_eq
  simp only [shearBlock,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,p₂,energy,Q]
  ring


end Band

end Residual

end Subthree.Frob
