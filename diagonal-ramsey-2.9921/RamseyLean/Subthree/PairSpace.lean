import Subthree.BlockUnion

/-! The closed span of products of weighted two-slot moments. Each
pair has its own weight, using the same row distribution. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))

variable {μ T} (h : HasMoments μ T)

variable [Fintype D] [DecidableEq D]

def pairedVector (e : Bool × D ≃ A) (f : D → Mask W) : Seq (Slots A I) :=
  assemble e (fun d => mass Bool h (f d))

def pairTerms (A : Type) [Fintype A] [DecidableEq A] : Set (Space (Slots A I)) :=
  {v | ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
    (e : Bool × D ≃ A) (f : D → Mask W), image (pairedVector h e f) = v}

def pairs (A : Type) [Fintype A] [DecidableEq A] : Submodule ℝ (Space (Slots A I)) :=
  (Submodule.span ℝ (pairTerms h A)).topologicalClosure

instance pairs_complete (A : Type) [Fintype A] [DecidableEq A] : CompleteSpace ↥(pairs h A) :=
  (Submodule.span ℝ (pairTerms h A)).isClosed_topologicalClosure.completeSpace_coe

lemma paired_member (e : Bool × D ≃ A) (f : D → Mask W) :
    image (pairedVector h e f) ∈ pairs h A :=
  (Submodule.span ℝ (pairTerms h A)).le_topologicalClosure
    (Submodule.subset_span ⟨D,‹_›,‹_›,e,f,rfl⟩)

theorem odd_pairs (ha : Odd (Fintype.card A)) : pairs h A = ⊥ := by
  apply bot_unique
  apply Submodule.topologicalClosure_minimal _ _ (by simp)
  apply Submodule.span_le.mpr
  rintro _ ⟨D,_,_,e,_,_⟩
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_bool] at hc
  obtain ⟨k,hk⟩ := ha
  omega

def Captured (A : Type) [Fintype A] [DecidableEq A] :=
  ∀ f : Mask W, image (mass A h f) ∈ pairs h A

end Tensor
end Subthree.Frob
