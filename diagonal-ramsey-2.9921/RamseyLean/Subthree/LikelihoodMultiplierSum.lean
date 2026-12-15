import Subthree.LikelihoodBudgetCalculus

/-! Polynomial multipliers of bounded size and addition of two multipliers. -/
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

lemma Poly.multiplier (hf : Poly f) (hb : 0 ≤ b)
    (h : ∀ s τ u, parameters s τ ∈ boxSet L → |f s τ u| ≤ b) :
    Multiplier L f :=
  ⟨⟨b,hb,h⟩,fun _ hg => (hg.mul hf).approaches L⟩

lemma Multiplier.fixed (r L : ℝ) : Multiplier L (fun _ _ _ => r) :=
  (Poly.fixed r).multiplier (abs_nonneg r) (fun _ _ _ _ => le_rfl)

lemma Multiplier.add (hf : Multiplier L f) (hg : Multiplier L g) :
    Multiplier L (fun s τ u => f s τ u + g s τ u) := by
  obtain ⟨a,ha,h₁⟩ := hf.1
  obtain ⟨b,hb,h₂⟩ := hg.1
  refine ⟨⟨a+b,add_nonneg ha hb,fun s τ u h =>
    (abs_add_le _ _).trans (add_le_add (h₁ s τ u h) (h₂ s τ u h))⟩,?_⟩
  intro q hq ε he
  obtain ⟨p,e,hp,hb,hf⟩ := hf.2 q hq _ (half_pos he)
  obtain ⟨r,d,hr,hd,hg⟩ := hg.2 q hq _ (half_pos he)
  refine ⟨_,_,hp.add hr,(hb.add hd).relax (add_halves _).le,?_⟩
  intro s τ u h
  dsimp only
  rw [mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hf s τ u h) (hg s τ u h))

end Chaos

end Subthree.Frob.Residual.Retain
