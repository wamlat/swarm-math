import Subthree.RectangleLimit

/-! The unassigned piece is perpendicular to both generated spaces. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)]

namespace Generator
variable {G : Set (Generator I J n)} {H : Set (Generator I L n)}
  {E F R : Projector I} {D D' : RowOp I n} {hp : D.Positive} {hq : D'.Positive}

namespace Decomposition
variable (d : Decomposition G H D hp E F R)

include d in
lemma first_mem : (hp.piece E).elem ∈ generated G :=
  d.first.symm ▸ target_mem G D

include d in
lemma second_mem : (hp.piece F).elem ∈ generated H :=
  d.second.symm ▸ target_mem H D

include d in
lemma rest_first (ho : generated G ≤ (generated H)ᗮ) {x : Space (Mats I I)}
    (hx : x ∈ generated G) : ⟪x,(hp.piece R).elem⟫ = 0 := by
  have ht : ⟪D.elem-(hp.piece E).elem,x⟫ = 0 := by
    rw [d.first]
    exact Submodule.starProjection_inner_eq_zero _ _ hx
  have ha := d.split.sum_elem hp
  have hb := (Submodule.mem_orthogonal' _ _).mp (ho hx) _ d.second_mem
  rw [← ha,add_assoc,add_sub_cancel_left,real_inner_comm,inner_add_right,hb,
    zero_add] at ht
  exact ht

include d in
lemma rest_second (ho : generated G ≤ (generated H)ᗮ) {x : Space (Mats I I)}
    (hx : x ∈ generated H) : ⟪x,(hp.piece R).elem⟫ = 0 := by
  have ht : ⟪D.elem-(hp.piece F).elem,x⟫ = 0 := by
    rw [d.second]
    exact Submodule.starProjection_inner_eq_zero _ _ hx
  have hb := (Submodule.mem_orthogonal _ _).mp (ho d.first_mem) _ hx
  rw [← d.split.sum_elem hp,add_right_comm,add_sub_cancel_right,
    real_inner_comm,inner_add_right,hb,zero_add] at ht
  exact ht

end Decomposition
end Generator
end Subthree.Frob
