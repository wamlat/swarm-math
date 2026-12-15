import Subthree.SectionFourth

/-! Cauchy–Schwarz bounds the squared norm of a product by the two fourth powers. -/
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
  {U H : Type} [Fintype U] [Fintype H]

lemma quartic_cross (M : Matrix I J ℝ) (N : Matrix J K ℝ) :
    ‖M*N‖^2 ≤ ‖M*Mᵀ‖*‖N*Nᵀ‖ := by
  have hh := cross_bound M Nᵀ
  rwa [Matrix.transpose_transpose,← gram_norm M] at hh

lemma quartic_pair {X : W → Matrix I J ℝ} {Y : W → Matrix K L ℝ}
    (hx : quartic μ X ≤ a) (hy : quartic μ Y ≤ a) :
    μ.mean (fun i => ‖X i * (X i)ᵀ‖*‖Y i * (Y i)ᵀ‖) ≤ a := by
  set f := fun i => ‖X i * (X i)ᵀ‖
  set g := fun i => ‖Y i * (Y i)ᵀ‖
  have hh (i : W) : 2*(f i*g i) ≤ f i^2+g i^2 := by linarith only [sq_nonneg (f i-g i)]
  have he := μ.mean_mono hh
  rw [Weights.mean_scale,Weights.mean_add] at he
  exact le_of_mul_le_mul_left ((he.trans (add_le_add hx hy)).trans_eq (two_mul a).symm)
    zero_lt_two

lemma quartic_product {X : W → Matrix I J ℝ} {Y : W → Matrix J K ℝ}
    (hx : quartic μ X ≤ a) (hy : quartic μ Y ≤ a) :
    μ.mean (fun i => ‖X i * Y i‖^2) ≤ a :=
  (μ.mean_mono fun _ => quartic_cross _ _).trans (quartic_pair hx hy)

end Localize

end Residual

end Subthree.Frob
