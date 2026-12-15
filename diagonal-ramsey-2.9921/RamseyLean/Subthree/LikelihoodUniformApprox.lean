import Subthree.LikelihoodMultiplierPolynomial

/-! A small uniform error costs little even after multiplying by an arbitrary fixed polynomial. -/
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

lemma Approaches.uniform (hL : 0 ≤ L)
    (ha : ∀ δ : ℝ, 0 < δ → ∃ g, Multiplier L g ∧
      ∀ s τ u, parameters s τ ∈ boxSet L → |f s τ u - g s τ u| ≤ δ)
    (hw : Poly h) : Approaches L (fun s τ u => h s τ u * f s τ u) := by
  intro ε he
  obtain ⟨C,hC,hc⟩ := hw.square_budget hL
  have hδ := div_pos (half_pos he) (by positivity : 0 < C+1)
  obtain ⟨g,hg,hx⟩ := ha _ hδ
  obtain ⟨p,e,hp,hb,hy⟩ := hg.2 h hw _ (half_pos he)
  have ht : ε/2/(C+1)*(C+1) + ε/2 ≤ ε := by
    rw [div_mul_cancel₀ _ (by positivity),add_halves]
  refine ⟨p,_,hp,((((hc.add (Budget.fixed L 1)).scale hδ.le).add hb).relax ht),?_⟩
  intro s τ u hs
  apply (abs_sub_le _ (h s τ u * g s τ u) _).trans
  apply add_le_add _ (hy s τ u hs)
  rw [← mul_sub,abs_mul,mul_comm]
  apply mul_le_mul (hx s τ u hs) _ (abs_nonneg _) hδ.le
  exact (show ∀ z : ℝ, |z| ≤ z^2+1 from fun z => by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z+1),sq_nonneg (z-1)]) _

end Chaos

end Subthree.Frob.Residual.Retain
