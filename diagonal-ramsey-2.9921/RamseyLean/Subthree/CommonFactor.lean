import Subthree.ApproximateProjection

/-! A common approximate support for any finite set of operators.
Finite families of generators can be packed into one generator when
each of their rectangular vectors can be extracted by a bounded map
on the right. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Generator
variable {G : Set (Generator I J n)}

def Extracts (A B : Generator I J n) :=
  ∃ R : Multiplier J J, (R.right I).lift A.elem = B.elem

lemma Extracts.fix {A B : Generator I J n} (h : A.Extracts B) {E : Projector I}
    (he : E.left J A.elem = A.elem) : E.left J B.elem = B.elem := by
  obtain ⟨R,hr⟩ := h
  rw [← hr,Projector.left,← E.action.commute]
  exact congrArg (R.right I).lift he

def Preserves (D : RowOp I n) (G : Set (Generator I J n)) :=
  ∀ A ∈ G, D.act J A.elem ∈ Support.span G

structure Witness (G : Set (Generator I J n)) (E : Projector I) : Prop where
  member : ∃ x : Seq (Mats I I), (∀ i, x.val i = (n i:ℝ)⁻¹ • E.P i) ∧ image x ∈ generated G
  acts : ∀ D : RowOp I n, Preserves D G → E.right I D.elem ∈ generated G

variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]

structure Admissible (G : Set (Generator I J n)) : Prop where
  packed : ∀ s : Finset ↥G, ∃ A ∈ G, ∀ B ∈ s, A.Extracts B.val
  support : ∀ A ∈ G, Nonempty (Support A)
  algebra : ∀ A ∈ G, ∃ F : Coeff J, Support.TraceCondition A F ∧
    Support.Insertions A F G (generated G)

theorem Admissible.witness (hg : Admissible G) (s : Finset ↥G) :
    ∃ E : Projector I, Witness G E ∧ Recovers E s := by
  obtain ⟨A,ha,hex⟩ := hg.packed s
  obtain ⟨S⟩ := hg.support A ha
  obtain ⟨F,hf,hi⟩ := hg.algebra A ha
  obtain ⟨E,x,hx,he,hm,hd⟩ := S.realization hf hi
    (Submodule.isClosed_topologicalClosure _) (Support.in_span ha)
  refine ⟨E,⟨⟨x,hx,hm⟩,?_⟩,fun B hb => (hex B hb).fix he⟩
  intro D hD
  have eq : E.right I D.elem = (D.left I).lift (image x) := by
    rw [RowOp.elem,Projector.right,Maps.lift_image,Maps.lift_image]
    apply congrArg Ultra.image
    apply Ultra.Seq.ext
    intro i
    change ((n i:ℝ)⁻¹ • D.T i) * E.P i = D.T i * x.val i
    rw [hx,Matrix.smul_mul,Matrix.mul_smul]
  rw [eq]
  exact hd D.toMultiplier (hD _ ha)

theorem Admissible.approx (hg : Admissible G) {B : Type} [Fintype B] (D : B → RowOp I n)
    (hd : ∀ j, Preserves (D j) G) {ε : ℝ} (he : 0 < ε) :
    ∃ E : Projector I, Witness G E ∧
      ∀ j, ‖target G (D j)-E.right I (D j).elem‖ ≤ ε := by
  obtain ⟨s,hs⟩ := family_required G D he
  obtain ⟨E,hw,hf⟩ := hg.witness s
  exact ⟨E,hw,fun j => hs E hf j (hw.acts _ (hd j))⟩

end Generator
end Subthree.Frob
