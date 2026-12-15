import Subthree.ImageEnergy

/-! Both flattenings have linear Frobenius norm and the first intermediate vector has linear mean squared length. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

namespace Prepared
variable (h : Prepared μ x y n D ξ K₁)
include h

lemma form_primary : ‖form μ n x x y‖ ≤ n*D := by
  have hn := h.first.power
  have hd := h.first.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [form_first,mul_pow]
  exact mul_le_mul_of_nonneg_left (h.first.mixed_bound h.last) (sq_nonneg _)

lemma form_secondary : ‖form μ n y x x‖ ≤ n*D := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.first.power.le h.first.pos.le),form_last,mul_pow]
  exact mul_le_mul_of_nonneg_left (h.first.mixed_bound h.last) (sq_nonneg _)

lemma first_length :
    μ.mean (fun i => ‖firstStep μ n x y i‖^2) ≤ K₁*D^2*n := by
  have hh := image_energy h.primary h.level.le h.form_primary h.first.pos.le
    (product_second h.first h.last)
  exact hh.trans_eq (by ring)

end Prepared

end Localize

end Residual

end Subthree.Frob
