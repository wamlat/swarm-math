import Subthree.PackingMoves

/-! The full coefficient difference is the antisymmetric part of a polynomial in the table differences. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

variable {D : Finset A} {i j : A} {k : Bool}

variable [Fintype A]

def directed (D : Finset A) (i : A) (β γ : Finset A → ℝ) :=
  (-1/2 : ℝ) * ∑ m : Move D i,
    (∏ B ∈ m.blocks, (β B-γ B)) * series γ (covered m.blocks)ᶜ

lemma directed_eq (D : Finset A) (i : A) (β γ : Finset A → ℝ) :
    directed D i β γ = (-1/2 : ℝ) * (exchange D i true β γ + exchange D i false β γ) := by
  rw [directed,sum_moves D i (fun R => (∏ B ∈ R, (β B-γ B)) * series γ (covered R)ᶜ),
    Fintype.sum_bool]
  rfl

theorem difference (h₀ : β ∅ = γ ∅) (h₁ : β univ = γ univ)
    (D : Finset A) (i : A) :
    series γ univ - series β univ = directed D i β γ - directed D i γ β := by
  have ht := exchange_eq h₀ h₁ D i true
  have hf := exchange_eq h₀ h₁ D i false
  rw [directed_eq,directed_eq]
  simp only [Bool.not_true,Bool.not_false] at ht hf
  linarith only [ht,hf]

end Slots

end Subthree.Frob
