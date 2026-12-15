import Subthree.SupportMembership

/-! Simultaneous membership of a projection and its left products
by all operators preserving the given rectangular space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

lemma Multiplier.commute (D : Multiplier I I) (E : Multiplier J K)
    (x : Space (Mats I J)) :
    (E.right I).lift ((D.left J).lift x) = (D.left K).lift ((E.right I).lift x) := by
  obtain ⟨y,rfl⟩ := representative x
  rw [Maps.lift_image,Maps.lift_image,Maps.lift_image,Maps.lift_image]
  exact congrArg Ultra.image (Ultra.Seq.ext fun i => Matrix.mul_assoc (D.T i) (y.val i) (E.T i))

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]

namespace Support
variable {A : Generator I J n} (S : Support A)

variable {F : Coeff J} {M : Submodule ℝ (Space (Mats I I))}
    {G : Set (Generator I J n)}

lemma on_elem (m : ℕ) :
    ((S.back m).right I).lift A.elem = image (S.u m) := by
  rw [S.middle_eq,S.u_middle]

lemma soft_mem (ha : TraceCondition A F) (hi : Insertions A F G M)
    (hm : IsClosed (M : Set (Space (Mats I I)))) (hx : A.elem ∈ span G) (m : ℕ) :
    image (S.u m) ∈ M := by
  have h := S.of_span ha hi hm hx m
  rwa [S.on_elem,project_ops (S.u_ops m)] at h

lemma action_mem (ha : TraceCondition A F) (hi : Insertions A F G M)
    (hm : IsClosed (M : Set (Space (Mats I I)))) (D : Multiplier I I)
    (hx : (D.left J).lift A.elem ∈ span G) (m : ℕ) :
    (D.left I).lift (image (S.u m)) ∈ M := by
  have h := S.of_span ha hi hm hx m
  rwa [D.commute,S.on_elem,D.left_projection,project_ops (S.u_ops m)] at h

include S in
theorem realization (ha : TraceCondition A F) (hi : Insertions A F G M)
    (hm : IsClosed (M : Set (Space (Mats I I)))) (hx : A.elem ∈ span G) :
    ∃ (E : Projector I) (x : Seq (Mats I I)),
      (∀ i, x.val i = (n i:ℝ)⁻¹ • E.P i) ∧ E.left J A.elem = A.elem ∧ image x ∈ M ∧
      ∀ D : Multiplier I I, (D.left J).lift A.elem ∈ span G →
        (D.left I).lift (image x) ∈ M := by
  obtain ⟨E,x,he,ha',ht⟩ := S.select_projection
  refine ⟨E,x,he,ha',hm.mem_of_tendsto ht (Eventually.of_forall (S.soft_mem ha hi hm hx)),?_⟩
  intro D hd
  exact hm.mem_of_tendsto (((D.left I).lift.continuous.tendsto _).comp ht)
    (Eventually.of_forall (S.action_mem ha hi hm D hd))

end Support
end Subthree.Frob
