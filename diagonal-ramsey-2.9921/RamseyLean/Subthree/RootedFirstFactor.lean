import Subthree.RootedPrimitiveSpace

/-! On a product, the rooted projection acts on the first factor alone. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable (e : B ⊕ C ≃ A)

abbrev uniformSplit (e : B ⊕ C ≃ A) (I : ℕ → Type) (i : ℕ) := glue e (I i)

lemma prim_member (u : Space (Slots B I)) : Primitive (prim B I u) :=
  primitive_iff.mp ((primitiveSpace B I).starProjection_apply_mem _)

lemma prim_test (u : Space (Slots B I)) {v : Space (Slots B I)} (hv : Primitive v) :
    ⟪prim B I u,v⟫ = ⟪u,v⟫ := by
  have ht := (primitiveSpace B I).starProjection_inner_eq_zero u v (primitive_iff.mpr hv)
  exact (sub_eq_zero.mp ((inner_sub_left ..).symm.trans ht)).symm

lemma projection_equal (x y : Space (Slots A I))
    (ht : ∀ (u : Seq (Slots B I)) (v : Seq (Slots C I)), Primitive (image u) →
      ⟪x,image (combine e u v)⟫ = ⟪y,image (combine e u v)⟫) :
    proj e x = proj e y := by
  rw [← sub_eq_zero,← map_sub,proj,Submodule.starProjection_apply_eq_zero_iff]
  apply perpendicular
  intro u v hu
  rw [inner_sub_left,ht u v hu,sub_self]

lemma join_member {u : Space (Slots B I)} (hu : Primitive u) (v : Space (Slots C I)) :
    join (uniformSplit e I) u v ∈ block I e := by
  obtain ⟨x,rfl⟩ := representative u
  obtain ⟨y,rfl⟩ := representative v
  rw [join_image]
  exact member e hu y

lemma proj_join (u : Space (Slots B I)) (v : Space (Slots C I)) :
    proj e (join (uniformSplit e I) u v) = join (uniformSplit e I) (prim B I u) v := by
  have hr := join_member e (prim_member u) v
  refine (projection_equal e _ _ ?_).trans (Submodule.starProjection_eq_self_iff.mpr hr)
  intro x y hx
  change ⟪_,image (boxes (uniformSplit e I) x y)⟫ = ⟪_,image (boxes (uniformSplit e I) x y)⟫
  rw [join_test,join_test,prim_test u hx]

end Subthree.Frob.Tensor.Rooted
