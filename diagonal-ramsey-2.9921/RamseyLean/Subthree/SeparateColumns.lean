import Subthree.RemovedQuadratics

/-! Represent either contraction of an element on product coordinates by a bounded sequence of columns. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

open Tensor

lemma as_multiplier (Z : Seq (Mats I J)) :
    ∃ A : Multiplier I J, A.T = Z.val := by
  obtain ⟨c,hc⟩ := Z.controlled.bound
  have hp : 0 ≤ c := (norm_nonneg _).trans hc.exists.choose_spec
  exact ⟨⟨Z.val,c,hp,hc.mono fun i hi => Op.weaken (op_of_frob (Z.val i)) hi⟩,rfl⟩

lemma rank_eval (Z : Seq (Mats I J)) (A : Multiplier I J) (h : A.T = Z.val)
    (x : VectorSpace I) (y : VectorSpace J) :
    ⟪rankOne x y,image Z⟫ = ⟪image x,image ((A.left ScalarIndex).sectionMap y)⟫ := by
  unfold rankOne
  apply tendsto_nhds_unique (image_inner _ _)
  apply (image_inner x ((A.left ScalarIndex).sectionMap y)).congr'
  refine Eventually.of_forall fun i => ?_
  change ⟪x.val i,A.T i * y.val i⟫ = ⟪x.val i * (y.val i)ᵀ,Z.val i⟫
  rw [h,move_right,Matrix.transpose_transpose]

lemma rank_eval_adj (Z : Seq (Mats I J)) (A : Multiplier I J) (h : A.T = Z.val)
    (x : VectorSpace I) (y : VectorSpace J) :
    ⟪rankOne x y,image Z⟫ = ⟪image ((A.adj.left ScalarIndex).sectionMap x),image y⟫ := by
  rw [rank_eval Z A h,← Maps.lift_image,real_inner_comm,Multiplier.left_adjoint,
    Maps.lift_image,real_inner_comm]

lemma rank_inner (x u : VectorSpace I) (y v : VectorSpace J) :
    ⟪rankOne x y,rankOne u v⟫ = ⟪image x,image u⟫ * ⟪image y,image v⟫ := by
  unfold rankOne
  apply tendsto_nhds_unique (image_inner _ _)
  apply ((image_inner x u).mul (image_inner y v)).congr'
  refine Eventually.of_forall fun i => ?_
  have he := box_inner (Equiv.refl (I i × J i)) (x.val i) (u.val i) (y.val i) (v.val i)
  rw [← flat_inner (Equiv.refl (I i × J i)),box_flat,box_flat] at he
  exact he.symm

end Subthree.Frob
