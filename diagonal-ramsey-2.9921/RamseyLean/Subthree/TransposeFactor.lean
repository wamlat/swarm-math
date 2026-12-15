import Subthree.SimultaneousAction

/-! Transposition preserves the closed generated space. Consequently
the projection of any symmetric row operator stays symmetric. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

lemma flip_inner (x y : Space (Mats I I)) :
    ⟪(flip I I).lift x,y⟫ = ⟪x,(flip I I).lift y⟫ := by
  apply Maps.adjoints
  refine Eventually.of_forall fun i A B => ?_
  change ⟪Aᵀ,B⟫ = ⟪A,Bᵀ⟫
  rw [← inner_transpose A Bᵀ,Matrix.transpose_transpose]

namespace Generator
variable (G : Set (Generator I J n))

lemma flip_product (X Y : Generator I J n) :
    (flip I I).lift (image (X.pair Y)) = image (Y.pair X) := by
  rw [Maps.lift_image]
  apply congrArg Ultra.image
  apply Ultra.Seq.ext
  intro i
  change (X.T i * (Y.T i)ᵀ)ᵀ = Y.T i * (X.T i)ᵀ
  rw [Matrix.transpose_mul,Matrix.transpose_transpose]

lemma flip_mem (x : Space (Mats I I)) (hx : x ∈ generated G) :
    (flip I I).lift x ∈ generated G := by
  let M := Submodule.span ℝ (factors G)
  have hs : M ≤ M.comap (flip I I).lift.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,hx,Y,hy,rfl⟩
    change (flip I I).lift (project n (image (X.pair Y))) ∈ M
    rw [← flip_projection,flip_product]
    exact Submodule.subset_span ⟨Y,hy,X,hx,rfl⟩
  have hm : Set.MapsTo (flip I I).lift (M : Set _) (M : Set _) := fun _ h => hs h
  exact hm.closure (flip I I).lift.continuous hx

lemma flip_target (D : RowOp I n) (hd : (flip I I).lift D.elem = D.elem) :
    (flip I I).lift (target G D) = target G D := by
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact flip_mem G _ (target_mem G D)
  rw [Submodule.mem_orthogonal']
  intro y hy
  have h := Submodule.starProjection_inner_eq_zero D.elem _ (flip_mem G y hy)
  rw [inner_sub_left,← flip_inner,← flip_inner,hd] at h
  rwa [inner_sub_left]

end Generator
end Subthree.Frob
