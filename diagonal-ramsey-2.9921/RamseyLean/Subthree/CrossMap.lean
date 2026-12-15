import Subthree.LinearRate

/-! Encode all pairwise products of a matrix family in one rectangular matrix. -/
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

def crossMap (A : J → Matrix I K ℝ) : Matrix (J × J) (K × K) ℝ :=
  Matrix.of fun p q => ((A p.1)ᵀ * A p.2) q.1 q.2

lemma crossMap_norm (A : J → Matrix I K ℝ) :
    ‖crossMap A‖^2 = ‖sumGram A‖^2 := by
  rw [norm_square,← real_inner_self_eq_norm_sq,sumGram]
  simp only [Fintype.sum_prod_type,crossMap,Matrix.of_apply,inner_sum,sum_inner,swap_pair,
    real_inner_self_eq_norm_sq]
  simp only [norm_square]
  rw [sum_comm (f := fun i j => ∑ k, ∑ l, ((A i)ᵀ * A j) k l ^ 2)]

omit [Fintype J] in
lemma crossMap_entry (A : J → Matrix I K ℝ) (v : Vec K) (j l : J) :
    (crossMap A * box (Equiv.refl _) v v) (j,l) () = ⟪A j*v,A l*v⟫ := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,move_left,← Matrix.mul_assoc,entries]
  apply sum_congr rfl
  intro k _
  conv_rhs => rw [Matrix.mul_apply,mul_sum]
  apply sum_congr rfl
  intro p _
  change ((A j)ᵀ*A l) k p * (v k () * v p ()) = _
  ring


end Residual

end Subthree.Frob
