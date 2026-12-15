import Subthree.FamilyProduct

/-! Operator norm and Frobenius norm bounds for a single attachment use opposite Gram sums. -/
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

variable {A : K → Matrix J I ℝ}

variable {Y : L → Matrix I V ℝ} {K₂ : ℝ}

lemma connect_op (hl : Op (sumGram A) (K₁^2)) (hk : 0 ≤ K₁)
    (hy : Op (table Y) K₂) (hh : 0 ≤ K₂) :
    Op (table (connect A Y)) (K₁*K₂) := by
  apply (table_iff (mul_nonneg hk hh)).mpr
  intro v
  rw [linear_connect,mul_pow,Fintype.sum_prod_type,mul_assoc]
  apply (synthesis hl (sq_nonneg _) _).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  exact (table_iff hh).mp hy (fibre v k)

lemma connect_size (hr : Op (sumGram (fun k => (A k)ᵀ)) (K₁^2)) (hk : 0 ≤ K₁)
    (Y : L → Matrix I V ℝ) :
    ‖table (connect A Y)‖ ≤ K₁ * ‖table Y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,table_norm,table_norm,Fintype.sum_prod_type,sum_comm,mul_sum]
  apply sum_le_sum
  intro l _
  exact total_left hr (Y l)

end Localize

end Residual

end Subthree.Frob
