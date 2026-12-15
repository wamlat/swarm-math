import Subthree.BiasSubquadratic

/-! Any moment controlled by arbitrarily small multiples of a quadratic next moment has subquadratic growth. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}

lemma QuadForm.upper (hg : QuadForm g) :
    ∃ A B : ℝ, 0 < B ∧ ∀ t, g t ≤ A + B*t^2 := by
  obtain ⟨a,b,c,he⟩ := hg
  refine ⟨a+b^2,1+|c|,by positivity,fun t => ?_⟩
  rw [he]
  nlinarith [sq_nonneg (b-t),sq_nonneg (b+t),sq_nonneg b,sq_nonneg t,
    mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg t)]

def Below (f g : ℝ → ℝ) := ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ t, f t ≤ C + δ * g t

lemma Below.small (h : Below f g) (hg : QuadForm g) : Small f := by
  intro ε hε
  obtain ⟨A,B,hB,he⟩ := hg.upper
  obtain ⟨C,hC⟩ := h (ε / B) (div_pos hε hB)
  refine ⟨C + ε/B*A,fun t => (hC t).trans ?_⟩
  have hl := mul_le_mul_of_nonneg_left (he t) (div_pos hε hB).le
  rw [mul_add,← mul_assoc,div_mul_cancel₀ _ hB.ne'] at hl
  linarith

end Subthree.Frob.Loeb.Bias
