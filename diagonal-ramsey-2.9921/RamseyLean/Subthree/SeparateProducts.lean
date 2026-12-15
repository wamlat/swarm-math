import Subthree.SeparateColumns

/-! Closed spaces of products whose two factors satisfy specified tests. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Sep
variable {P : VectorSpace I → Prop} {Q : VectorSpace J → Prop}
  {v : Space (Mats I J)}

def terms (P : VectorSpace I → Prop) (Q : VectorSpace J → Prop) :=
  {v : Space (Mats I J) | ∃ x y, P x ∧ Q y ∧ rankOne x y = v}

def products (P : VectorSpace I → Prop) (Q : VectorSpace J → Prop) :=
  (Submodule.span ℝ (terms P Q)).topologicalClosure

instance complete (P : VectorSpace I → Prop) (Q : VectorSpace J → Prop) :
    CompleteSpace ↥(products P Q) :=
  (Submodule.span ℝ (terms P Q)).isClosed_topologicalClosure.completeSpace_coe

lemma member {x : VectorSpace I} {y : VectorSpace J} (hx : P x) (hy : Q y) :
    rankOne x y ∈ products P Q :=
  (Submodule.span ℝ (terms P Q)).le_topologicalClosure (Submodule.subset_span ⟨x,y,hx,hy,rfl⟩)

lemma sub_separate : products P Q ≤ separate I J := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨x,y,_,_,rfl⟩
  exact ⟨x,y,rfl⟩

def misses (P : VectorSpace I → Prop) (x : VectorSpace I) :=
  ∀ a, P a → ⟪image x,image a⟫ = 0

def Supported (P : VectorSpace I → Prop) (Q : VectorSpace J → Prop) (v : Space (Mats I J)) :=
  ∀ x y, misses P x ∨ misses Q y → ⟪rankOne x y,v⟫ = 0

lemma supported_of_mem (hv : v ∈ products P Q) : Supported P Q v := by
  intro x y h
  have he : rankOne x y ∈ (products P Q)ᗮ := by
    rw [products,Submodule.orthogonal_closure,Submodule.mem_orthogonal']
    intro u hu
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a,b,ha,hb,rfl⟩ := hw
      rw [rank_inner]
      rcases h with h|h
      · rw [h a ha,zero_mul]
      rw [h b hb,mul_zero]
    | zero => exact inner_zero_right _
    | add _ _ _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
    | smul r _ _ ha => rw [real_inner_smul_right,ha,mul_zero]
  exact (Submodule.mem_orthogonal' _ _).mp he _ hv

end Sep
end Subthree.Frob
