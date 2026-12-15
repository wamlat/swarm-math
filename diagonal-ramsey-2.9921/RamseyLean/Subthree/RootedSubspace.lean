import Subthree.RootedExhaustion

/-! Closed span of products whose first factor is primitive. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

def generators (I : ℕ → Type) [∀ i, Fintype (I i)] (e : B ⊕ C ≃ A) :
    Set (Space (Slots A I)) :=
  {z | ∃ (x : Seq (Slots B I)) (y : Seq (Slots C I)),
    Primitive (image x) ∧ z = image (combine e x y)}

def block (I : ℕ → Type) [∀ i, Fintype (I i)] (e : B ⊕ C ≃ A) :=
  (Submodule.span ℝ (generators I e)).topologicalClosure

instance block_complete (I : ℕ → Type) [∀ i, Fintype (I i)] (e : B ⊕ C ≃ A) :
    CompleteSpace ↥(block I e) :=
  (Submodule.span ℝ (generators I e)).isClosed_topologicalClosure.completeSpace_coe

lemma member (e : B ⊕ C ≃ A) {x : Seq (Slots B I)} (hx : Primitive (image x))
    (y : Seq (Slots C I)) : image (combine e x y) ∈ block I e :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x,y,hx,rfl⟩)

lemma perpendicular (e : B ⊕ C ≃ A) {z : Space (Slots A I)}
    (h : ∀ (x : Seq (Slots B I)) (y : Seq (Slots C I)), Primitive (image x) →
      ⟪z,image (combine e x y)⟫ = 0) :
    z ∈ (block I e)ᗮ := by
  rw [block,Submodule.orthogonal_closure,Submodule.mem_orthogonal']
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,y,hx,rfl⟩ := hu
    exact h _ _ hx
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
  | smul r x _ hx => rw [real_inner_smul_right,hx,mul_zero]

def proj (e : B ⊕ C ≃ A) : Space (Slots A I) →L[ℝ] Space (Slots A I) :=
  (block I e).starProjection

lemma proj_mem (e : B ⊕ C ≃ A) (v : Space (Slots A I)) :
    proj e v ∈ block I e := (block I e).starProjection_apply_mem _

lemma proj_test (e : B ⊕ C ≃ A) (v : Space (Slots A I)) {w : Space (Slots A I)}
    (h : w ∈ block I e) : ⟪proj e v,w⟫ = ⟪v,w⟫ := by
  have ht := (Submodule.mem_orthogonal' (block I e) _).mp
    (Submodule.sub_starProjection_mem_orthogonal v) _ h
  exact (sub_eq_zero.mp ((inner_sub_left ..).symm.trans ht)).symm

end Subthree.Frob.Tensor.Rooted
