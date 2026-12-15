import Subthree.SplitCoordinates

/-! Classify the two positions of a pair relative to an arbitrary split. -/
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

namespace Retain
variable {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {A : Matrix I J ℝ} {Z : Matrix K L ℝ}

variable {A B C₀ D₀ : Type}
  {ι κ : D₀ → Type}

variable (g : B ⊕ C₀ ≃ A) (e : Bool × D₀ ≃ A)
open scoped Classical

def inside (d : D₀) (t : Bool) : Prop := ∃ b, g (.inl b) = e (t,d)

lemma right_slots (d : D₀) (t : Bool) :
    ¬inside g e d t ↔ ∃ c, g (.inr c) = e (t,d) := by
  constructor
  · intro h
    obtain ⟨b|c,hc⟩ := g.surjective (e (t,d))
    · exact (h ⟨b,hc⟩).elim
    exact ⟨c,hc⟩
  rintro ⟨c,hc⟩ ⟨b,hb⟩
  exact Sum.inl_ne_inr (g.injective (hb.trans hc.symm))

lemma left_pack :
    ∃ v : (Σ d, Pos (inside g e d)) ≃ B, ∀ d a, g (.inl (v ⟨d,a⟩)) = e (a,d) :=
  group_part e (inside g e) (fun b => g (.inl b)) (g.injective.comp Sum.inl_injective)
    (fun _ _ => Iff.rfl)

lemma right_pack :
    ∃ v : (Σ d, Neg (inside g e d)) ≃ C₀, ∀ d a, g (.inr (v ⟨d,a⟩)) = e (a,d) :=
  group_part e (fun d t => ¬inside g e d t) (fun c => g (.inr c))
    (g.injective.comp Sum.inr_injective) (right_slots g e)

lemma count_slots [Fintype B] [Fintype D₀] :
    (∑ d, Fintype.card (Pos (inside g e d))) = Fintype.card B := by
  obtain ⟨v,_⟩ := left_pack g e
  rw [← Fintype.card_sigma,Fintype.card_congr v]

end Retain

end Residual

end Subthree.Frob
