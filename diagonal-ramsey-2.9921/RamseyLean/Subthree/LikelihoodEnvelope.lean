import Subthree.RunReferenceTilts

/-! A polynomial error bound with small expectation, uniform over Gaussian references of bounded size. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}

def Budget (L ε : ℝ) (e : ScalarTest) : Prop :=
  Poly e ∧ ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] (b : Vec J)
    (T : Matrix I I ℝ), ‖b‖ ≤ L → ‖T‖ ≤ L → Tᵀ = T →
    Upper (stdLaw (I ⊕ J)) (standardTest e b T) ε

def Approx (L ε : ℝ) (f : ScalarTest) : Prop :=
  ∃ p e : ScalarTest, Poly p ∧ Budget L ε e ∧ ∀ s τ u, parameters s τ ∈ boxSet L →
    |f s τ u - p s τ u| ≤ e s τ u

def Approaches (L : ℝ) (f : ScalarTest) := ∀ ε : ℝ, 0 < ε → Approx L ε f

def Multiplier (L : ℝ) (f : ScalarTest) : Prop :=
  (∃ b : ℝ, 0 ≤ b ∧ ∀ s τ u, parameters s τ ∈ boxSet L → |f s τ u| ≤ b) ∧
    ∀ g : ScalarTest, Poly g → Approaches L (fun s τ u => g s τ u * f s τ u)

lemma Budget.fixed (L c : ℝ) : Budget L c (fun _ _ _ => c) := by
  refine ⟨Poly.fixed c,?_⟩
  intro I J _ _ _ b T _ _ _
  exact Upper.of_mean (Ent.HasMean.const _ c) le_rfl

lemma Budget.relax (he : Budget L ε e) (hle : ε ≤ δ) : Budget L δ e := by
  refine ⟨he.1,?_⟩
  intro I J _ _ _ b T hb ht hs
  exact (he.2 b T hb ht hs).weaken hle

end Chaos

end Subthree.Frob.Residual.Retain
