import Subthree.GeneratedSpaces

/-! A bounded map that preserves the bounded representatives in
both adjoint directions intertwines the two projections. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

theorem intertwine
    (A : Space (Mats I J) →L[ℝ] Space (Mats K L))
    (B : Space (Mats K L) →L[ℝ] Space (Mats I J))
    (had : ∀ x y, ⟪A x,y⟫ = ⟪x,B y⟫)
    (ha : ∀ x ∈ ops n I J, A x ∈ ops n K L)
    (hb : ∀ y ∈ ops n K L, B y ∈ ops n I J)
    (x : Space (Mats I J)) :
    project n (A x) = A (project n x) := by
  have hs : project n x ∈ closure (ops n I J : Set (Space (Mats I J))) :=
    ((stable n I J).orthogonalProjectionOnto x).property
  have hm : Set.MapsTo A (ops n I J) (ops n K L) := fun _ hx => ha _ hx
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact hm.closure A.continuous hs
  rw [stable,Submodule.orthogonal_closure,Submodule.mem_orthogonal']
  intro w hw
  rw [inner_sub_left,had,had,project_inner,project_ops (hb w hw),sub_self]

def flip (I J : ℕ → Type) [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] :
    Maps (Mats I J) (Mats J I) where
  A _ :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
  C := 1
  nn := zero_le_one
  bound := Eventually.of_forall fun _ X =>
    (Matrix.frobenius_norm_transpose X).le.trans_eq (one_mul _).symm

lemma flip_ops (x : Space (Mats I J)) (hx : x ∈ ops n I J) :
    (flip I J).lift x ∈ ops n J I := by
  obtain ⟨c,hc,u,rfl,hu⟩ := hx
  rw [Maps.lift_image]
  refine ⟨c,hc,_,rfl,?_⟩
  filter_upwards [hu] with i hi
  exact Op.transpose hi (div_nonneg hc (Nat.cast_nonneg _))

theorem flip_projection (x : Space (Mats I J)) :
    project n ((flip I J).lift x) = (flip I J).lift (project n x) := by
  apply intertwine _ (flip J I).lift _ flip_ops flip_ops
  apply Maps.adjoints
  refine Eventually.of_forall fun i A B => ?_
  change ⟪Aᵀ,B⟫ = ⟪A,Bᵀ⟫
  rw [← inner_transpose A Bᵀ,Matrix.transpose_transpose]

end Subthree.Frob
