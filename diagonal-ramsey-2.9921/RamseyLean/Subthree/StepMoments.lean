import Subthree.LinearImageMoment

/-! Each step has dimension-independent Gram moments controlled by finitely many input moments. -/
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

def firstCap (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (K₁ : ℝ) (p : ℕ) :=
  (K₁^2)^p * (gramMoment μ x (2*p) + gramMoment μ y (2*p))

lemma first_moment (p : ℕ) :
    gramMoment μ (firstStep μ n x y) p ≤ firstCap μ x y K₁ p := by
  apply (image_moment h.primary h.level μ (productRows x y) p).trans
  exact mul_le_mul_of_nonneg_left (product_moment μ x y p) (by positivity)

lemma second_moment (p : ℕ) :
    gramMoment μ (secondStep μ n x y) p ≤
      (K₁^2)^p * (gramMoment μ x (2*p) + firstCap μ x y K₁ (2*p)) := by
  apply (image_moment h.secondary h.level μ (productRows x (firstStep μ n x y)) p).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (product_moment μ x (firstStep μ n x y) p).trans (add_le_add le_rfl (h.first_moment _))

lemma second_length :
    μ.mean (fun i => ‖secondStep μ n x y i‖^2) ≤
      K₁*D*√(D^2+firstCap μ x y K₁ 4)*n := by
  have hm := (product_moment μ x (firstStep μ n x y) 2).trans
    (add_le_add h.first.fourth (h.first_moment 4))
  have hn := (gram_nonneg _ _ _).trans hm
  have he := image_energy h.secondary h.level.le h.form_secondary (Real.sqrt_nonneg _)
    (hm.trans_eq (Real.sq_sqrt hn).symm)
  exact he.trans_eq (by ring)

end Prepared

end Localize

end Residual

end Subthree.Frob
