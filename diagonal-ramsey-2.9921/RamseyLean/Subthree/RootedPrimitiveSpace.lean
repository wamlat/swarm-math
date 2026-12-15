import Subthree.RootedRecovery

/-! The projection onto primitive tensors, including the full space for one slot. -/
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

def reducibleTerms (A : Type) [Fintype A] [DecidableEq A] (I : ℕ → Type)
    [∀ i, Fintype (I i)] : Set (Space (Slots A I)) :=
  {v | ∃ (B C : Type) (_ : Fintype B) (_ : DecidableEq B) (_ : Fintype C)
    (_ : DecidableEq C) (_ : Nonempty B) (_ : Nonempty C) (e : B ⊕ C ≃ A)
    (x : Seq (Slots B I)) (y : Seq (Slots C I)), v = image (combine e x y)}

def primitiveSpace (A : Type) [Fintype A] [DecidableEq A] (I : ℕ → Type)
    [∀ i, Fintype (I i)] := (Submodule.span ℝ (reducibleTerms A I))ᗮ

instance primitive_complete (A : Type) [Fintype A] [DecidableEq A] (I : ℕ → Type)
    [∀ i, Fintype (I i)] : CompleteSpace ↥(primitiveSpace A I) :=
  (Submodule.span ℝ (reducibleTerms A I)).isClosed_orthogonal.completeSpace_coe

lemma primitive_iff {v : Space (Slots A I)} :
    v ∈ primitiveSpace A I ↔ Primitive v := by
  rw [primitiveSpace,Submodule.mem_orthogonal']
  constructor
  · intro h B C fb db fc dc nb nc e x y
    have ht : image (combine e x y) ∈ reducibleTerms A I := ⟨B,C,fb,db,fc,dc,nb,nc,e,x,y,rfl⟩
    exact h _ (Submodule.subset_span ht)
  intro h w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨B,C,_,_,_,_,_,_,e,x,y,rfl⟩ := hw
    exact h B C e x y
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
  | smul r x _ hx => rw [real_inner_smul_right,hx,mul_zero]

def prim (A : Type) [Fintype A] [DecidableEq A] (I : ℕ → Type) [∀ i, Fintype (I i)] :=
  (primitiveSpace A I).starProjection

end Subthree.Frob.Tensor.Rooted
