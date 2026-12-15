import Subthree.PairingCosts

/-! Classify the four labels up to reversing a pair or exchanging
the pairs. This finite statement is checked by kernel reduction. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

abbrev Four := Bool × Bool
abbrev p₀ : Four := (false,false)
abbrev p₁ : Four := (false,true)
abbrev p₂ : Four := (true,false)
abbrev p₃ : Four := (true,true)

abbrev Edge (a b p q : Four) := (a = p ∧ b = q) ∨ (a = q ∧ b = p)

abbrev Pattern (a b c d : Four) :=
  (Edge a b p₀ p₁ ∧ Edge c d p₂ p₃) ∨
  (Edge a b p₀ p₂ ∧ Edge c d p₁ p₃) ∨
  (Edge a b p₀ p₃ ∧ Edge c d p₁ p₂)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 8192 in
theorem four_patterns : ∀ a b c d : Four,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    Pattern a b c d ∨ Pattern c d a b := by
  unfold Pattern Edge
  decide +kernel

theorem order_pairs {D : Type} [Fintype D] (e : Bool × D ≃ Four) :
    ∃ u : Bool ≃ D, Pattern (e (false,u false)) (e (true,u false))
      (e (false,u true)) (e (true,u true)) := by
  have hc := Fintype.card_congr e
  simp only [Four,Fintype.card_prod,Fintype.card_bool] at hc
  let v : Bool ≃ D := Fintype.equivOfCardEq (by rw [Fintype.card_bool]; omega)
  let t := (Equiv.prodCongr (Equiv.refl Bool) v).trans e
  have h := four_patterns (t p₀) (t p₂) (t p₁) (t p₃)
    (t.injective.ne (by decide)) (t.injective.ne (by decide))
    (t.injective.ne (by decide)) (t.injective.ne (by decide))
    (t.injective.ne (by decide)) (t.injective.ne (by decide))
  rcases h with h|h
  · exact ⟨v,h⟩
  exact ⟨(Equiv.swap false true).trans v,h⟩

end Quad
end Subthree.Frob
