import Subthree.DesignatedSlot

/-! Promote subsets of the input labels to subsets of the full set of labels. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

open Coupling Observe
variable {p : A} {U₀ D₀ : Finset (Rest p)} {F : ℕ → ℝ} {X : A → W → Vec I}
  {L₀ τ H₀ : ℝ}

def promoted (S : Finset (Rest p)) : Finset A :=
  S.map (Function.Embedding.subtype _)

omit [Fintype A] [DecidableEq A] in
lemma promoted_card (S : Finset (Rest p)) : (promoted S).card = S.card := card_map _

omit [Fintype A] [DecidableEq A] in
lemma promoted_mem (S : Finset (Rest p)) (i : Rest p) :
    i.val ∈ promoted S ↔ i ∈ S := by
  exact Finset.mem_map' (Function.Embedding.subtype (fun i => i ≠ p)) (a := i)

omit [Fintype A] [DecidableEq A] in
lemma output_out (S : Finset (Rest p)) : p ∉ promoted S := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact i.property hi

lemma promoted_split (S : Finset (Rest p)) :
    Together {p} (promoted Sᶜ) (promoted S)ᶜ := by
  refine ⟨disjoint_singleton_left.mpr (output_out _),?_⟩
  ext i
  by_cases hi : i = p
  · subst i
    simp [output_out]
  let j : Rest p := ⟨i,hi⟩
  rw [mem_union,mem_singleton,or_iff_right hi,mem_compl,promoted_mem _ j,promoted_mem _ j,
    mem_compl]

lemma promoted_rest (S : Finset (Rest p)) :
    (promoted S)ᶜ.card = 1 + Sᶜ.card := by
  have h := promoted_split S
  rw [← h.2,card_union_of_disjoint h.1,card_singleton,promoted_card]

def downKey (S : Finset (Rest p)) (I : Type) : Key (promoted S) I ≃ Key S I :=
  (Finset.equivMap (Function.Embedding.subtype _) S).symm.arrowCongr (Equiv.refl _)

omit [Fintype I] [Nonempty I] [Fintype A] [DecidableEq A] in
lemma down_pick (S : Finset (Rest p)) (t : A → I) :
    downKey S I (pick (promoted S) t) = pick S (fun j => t j.val) := rfl

end Trim

end Residual

end Subthree.Frob
