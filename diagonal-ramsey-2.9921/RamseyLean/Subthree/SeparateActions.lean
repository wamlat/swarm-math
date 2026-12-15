import Subthree.SeparateFunctions

/-! Tests perpendicular to bounded representatives and to all
separate functions. They are preserved by operator multipliers. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

structure Test (n : ℕ → ℕ) (z : Space (Mats I J)) : Prop where
  kernel : project n z = 0
  rank : ∀ x y, ⟪rankOne x y,z⟫ = 0

theorem separate_iff {v : Space (Mats I J)} (hn : Tendsto n U atTop) :
    v - project n v ∈ separate I J ↔ ∀ z, Test n z → ⟪v,z⟫ = 0 := by
  rw [separate_test]
  constructor
  · intro h z hz
    have he := h z hz.rank
    rwa [inner_sub_left,project_inner,hz.kernel,inner_zero_right,sub_zero] at he
  intro h z hz
  have ht : Test n (z-project n z) := by
    constructor
    · rw [map_sub,project_fixed.mpr (show project n z ∈ stable n I J from
        ((stable n I J).orthogonalProjectionOnto z).property),sub_self]
    intro x y
    rw [inner_sub_right,← project_inner,rankOne_zero hn,hz,inner_zero_left,sub_zero]
  rw [inner_sub_left,project_inner,← inner_sub_right]
  exact h _ ht

namespace Multiplier
variable (A : Multiplier I J)

lemma rank_left (x : VectorSpace J) (y : VectorSpace K) :
    (A.left K).lift (rankOne x y) = rankOne ((A.left ScalarIndex).sectionMap x) y := by
  rw [rankOne,Maps.lift_image,rankOne]
  apply congrArg Ultra.image
  apply Ultra.Seq.ext
  intro i
  exact (Matrix.mul_assoc (A.T i) (x.val i) (y.val i)ᵀ).symm

lemma rank_right (x : VectorSpace K) (y : VectorSpace I) :
    (A.right K).lift (rankOne x y) = rankOne x ((A.adj.left ScalarIndex).sectionMap y) := by
  rw [rankOne,Maps.lift_image,rankOne]
  apply congrArg Ultra.image
  apply Ultra.Seq.ext
  intro i
  change x.val i * (y.val i)ᵀ * A.T i = x.val i * ((A.T i)ᵀ * y.val i)ᵀ
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

lemma test_left {z : Space (Mats J K)} (hz : Test n z) : Test n ((A.left K).lift z) := by
  constructor
  · rw [left_projection,hz.kernel,map_zero]
  intro x y
  rw [real_inner_comm,left_adjoint,rank_left,real_inner_comm,hz.rank]

lemma test_right {z : Space (Mats K I)} (hz : Test n z) : Test n ((A.right K).lift z) := by
  constructor
  · rw [right_projection,hz.kernel,map_zero]
  intro x y
  rw [real_inner_comm,right_adjoint,rank_right,real_inner_comm,hz.rank]

end Multiplier
end Subthree.Frob
