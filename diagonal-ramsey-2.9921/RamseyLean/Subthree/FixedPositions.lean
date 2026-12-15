import Subthree.BackToSlots

/-! A change on the right leaves the indicated slots on the left unchanged. -/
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

variable {E H : Type} {G : Matrix J K ℝ}

variable (g : B ⊕ C₀ ≃ A) (k : B ⊕ D₀ ≃ E) (q' : E → Prop)

def fixed (a : A) : Prop := ∃ b, g (.inl b) = a ∧ q' (k (.inl b))

def put (t : A → I) (y : D₀ → I) : E → I := glue k I ((glue g I).symm t |>.1,y)

omit [Fintype I] in
lemma put_true (hq : ∀ d, ¬ q' (k (.inr d))) (t s : A → I) (y z : D₀ → I)
    (he : ∀ a, fixed g k q' a → t a = s a) :
    ∀ a, q' a → put g k t y a = put g k s z a := by
  intro a ha
  obtain ⟨b|d,rfl⟩ := k.surjective a
  · simp only [put,glue_left,restrict_pair]
    exact he _ ⟨b,rfl,ha⟩
  exact (hq d ha).elim

omit [Fintype I] in
lemma put_false (t s : A → I) (y : D₀ → I)
    (he : ∀ a, ¬ fixed g k q' a → t a = s a) :
    ∀ a, ¬ q' a → put g k t y a = put g k s y a := by
  intro a ha
  obtain ⟨b|d,rfl⟩ := k.surjective a
  · simp only [put,glue_left,restrict_pair]
    apply he
    rintro ⟨b',hb,h⟩
    have he' := Sum.inl.inj (g.injective hb)
    exact ha (he' ▸ h)
  simp only [put,glue_right]

end Retain

end Residual

end Subthree.Frob
