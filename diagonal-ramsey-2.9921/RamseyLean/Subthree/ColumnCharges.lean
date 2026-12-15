import Subthree.CommutatorDual

/-! It suffices to bound the dual quadratic form separately on every column. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

def quadratic (M : Matrix W W ℝ) (w : W → ℝ) :=
  ∑ i, ∑ j, w i*M i j*w j

def ColumnCharge (M : Matrix W W ℝ) (d : W → ℝ) (b : ℝ) :=
  ∀ w : W → ℝ, 2*(∑ i, w i*d i) ≤ quadratic M w+b

lemma quadratic_norm (z : PositiveRoot M) (Z : Matrix W W ℝ) :
    ∑ j, quadratic M (fun i => Z i j) = ‖z.S*Z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,move_left,← Matrix.mul_assoc,z.gram,inner_entries,
    sum_comm (f := fun i j => Z i j * (M*Z) i j)]
  apply sum_congr rfl
  intro j _
  unfold quadratic
  exact sum_congr rfl fun i _ => by rw [Matrix.mul_apply,mul_sum]; simp only [mul_assoc]

lemma charge_of_columns (z : PositiveRoot M) (c : W → ℝ)
    (h : ∀ j, ColumnCharge M (fun i => Y i j) (c j)) :
    Charge z.S Y (∑ j, c j) := by
  intro Z
  rw [← quadratic_norm z,inner_entries,sum_comm,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j _ => h j fun i => Z i j

lemma weighted_difference [DecidableEq W] (hm : Mᵀ = M) (f : W → ℝ)
    (h : ∀ i j, f j-f i = X i j-X j i) :
    M*Matrix.diagonal f-Matrix.diagonal f*M = weighted M X-(weighted M X)ᵀ := by
  ext i j
  rw [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (f i),
    ← mul_sub,h,mul_sub,Matrix.sub_apply,Matrix.transpose_apply,weighted,Matrix.of_apply,
    Matrix.of_apply,← Matrix.transpose_apply M i j,hm]


end Coupling

end Subthree.Frob
