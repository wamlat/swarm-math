import Subthree.LikelihoodEnvelope

/-! A calculus of Gaussian expectation budgets, including a uniform bound for the square of any fixed test polynomial. -/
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

lemma Budget.scale (he : Budget L ε e) (hc : 0 ≤ c) :
    Budget L (c*ε) (fun s τ u => c * e s τ u) := by
  refine ⟨(Poly.fixed c).mul he.1,?_⟩
  intro I J _ _ _ b T hb ht hs
  exact (he.2 b T hb ht hs).scale hc

lemma Budget.add (he : Budget L ε e) (he' : Budget L δ e') :
    Budget L (ε+δ) (fun s τ u => e s τ u + e' s τ u) := by
  refine ⟨he.1.add he'.1,?_⟩
  intro I J _ _ _ b T hb ht hs
  exact (he.2 b T hb ht hs).add (he'.2 b T hb ht hs)

lemma Poly.square_budget (hf : Poly f) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ Budget L C (fun s τ u => (f s τ u)^2) := by
  obtain ⟨C,hC,hb⟩ := (hf.pow 2).normal_bound hL
  refine ⟨C,hC,hf.pow 2,?_⟩
  intro I J _ _ _ b T hu ht hs
  simpa only [standardTest,abs_pow,sq_abs] using! hb b T hu ht hs

lemma Poly.approaches (hf : Poly f) (L : ℝ) : Approaches L f := by
  intro ε he
  exact ⟨f,_,hf,(Budget.fixed L 0).relax he.le,fun _ _ _ _ => by simp⟩

end Chaos

end Subthree.Frob.Residual.Retain
