import Subthree.PackQuadratic

/-! The action of a Kronecker product on a vector becomes left
and right matrix multiplication after flattening. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

abbrev kron (A : Matrix I J ℝ) (B : Matrix K L ℝ) := Matrix.kronecker A B

abbrev flatten (z : Vec (I × J)) := flat (Equiv.refl _) z

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] in
lemma kron_transpose (A : Matrix I J ℝ) (B : Matrix K L ℝ) :
    (kron A B)ᵀ = kron Aᵀ Bᵀ := rfl

omit [Fintype I] [Fintype K] in
lemma kron_action (A : Matrix I J ℝ) (B : Matrix K L ℝ) (z : Vec (J × L)) :
    flatten (kron A B * z) = A * (flatten z * Bᵀ) := by
  ext i k
  change (kron A B * z) (i,k) () = _
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,mul_sum,Matrix.transpose_apply,
    kron]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  change A i j * B k l * z (j,l) () = A i j * (z (j,l) () * B k l)
  ring

lemma kron_op {A : Matrix I J ℝ} {B : Matrix K L ℝ}
    (ha : Op A C) (hb : Op B D) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    Op (kron A B) (C*D) := by
  apply op_of_cols (mul_nonneg hc hd)
  intro z
  rw [← flat_norm (Equiv.refl _) (kron A B * z),← flat_norm (Equiv.refl _) z]
  change ‖flatten (kron A B * z)‖ ≤ C*D*‖flatten z‖
  rw [kron_action,mul_assoc]
  exact (ha _).trans (mul_le_mul_of_nonneg_left (Op.right (Op.transpose hb hd) hd _) hc)

end Quad
end Subthree.Frob
