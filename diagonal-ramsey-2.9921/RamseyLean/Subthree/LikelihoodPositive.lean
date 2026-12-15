import Subthree.RunGaussianCriterion

/-! A quadratic error bound extends polynomial approximation to the positive part of an unbounded score. -/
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

lemma clipped_positive_error (hr : 0 < r) (z : ℝ) :
    |max 0 z - clipped r⁻¹ z| ≤ r*z^2 := by
  unfold clipped
  rcases le_total z r⁻¹ with h|h
  · rw [min_eq_left h,sub_self,abs_zero]
    positivity
  have hz := (inv_pos.mpr hr).le.trans h
  rw [min_eq_right h,max_eq_right hz,max_eq_right (inv_pos.mpr hr).le,
    abs_of_nonneg (sub_nonneg.mpr h)]
  have hu := mul_le_mul_of_nonneg_left h hr.le
  rw [mul_inv_cancel₀ hr.ne'] at hu
  nlinarith [inv_pos.mpr hr,mul_le_mul_of_nonneg_right hu hz]

theorem Poly.positive_approx (hf : Poly f) (hL : 0 ≤ L) :
    Approaches L (fun s τ u => max 0 (f s τ u)) := by
  intro ε he
  obtain ⟨C,hC,hc⟩ := hf.square_budget hL
  let r := ε/2/(C+1)
  have hr : 0 < r := by unfold r; positivity
  have ht : BoundedTest (clipped r⁻¹) :=
    BoundedTest.clamp (φ := fun z => z) continuous_id (inv_pos.mpr hr).le
  obtain ⟨p,e,hp,hb,h⟩ := hf.bounded_approx hL ht _ (half_pos he)
  have hl : r*C + ε/2 ≤ ε := by
    have h₁ : r*(C+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨p,_,hp,((hc.scale hr.le).add hb).relax hl,?_⟩
  intro s τ u hs
  exact (abs_sub_le _ _ _).trans (add_le_add (clipped_positive_error hr _) (h s τ u hs))

lemma Approaches.neg (hf : Approaches L f) : Approaches L (fun s τ u => -f s τ u) := by
  intro ε he
  obtain ⟨p,e,hp,hb,h⟩ := hf ε he
  refine ⟨_,e,(Poly.fixed 0).sub hp,hb,?_⟩
  intro s τ u hs
  rw [zero_sub,neg_sub_neg,abs_sub_comm]
  exact h s τ u hs

end Chaos

end Subthree.Frob.Residual.Retain
