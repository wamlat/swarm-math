import Subthree.LikelihoodSquareDensity

/-! Compute the exponential moment of a finite weighted sum of centered normal squares. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
open Ent (HasMean)
open Ent.Normal (turn turn_law turn_meas stretch slide surplus gain)
variable {I J K Ω : Type} [Fintype I] [Fintype J] [Fintype K] [MeasurableSpace Ω]
  {μ : Measure Ω} {x r d : ℝ} {a : I → ℝ}

def centeredSquares (a w : I → ℝ) := ∑ i, a i * ((w i)^2-1)

lemma squares_transform (a : I → ℝ) (r : ℝ) (h : ∀ i, 2*r*a i < 1) :
    HasMean (stdLaw I) (fun w => exp (r * centeredSquares a w))
      (exp ((∑ i, Regular.f (2*r*a i)) / 2)) := by
  have hm := stretch_mean (a := fun i => width (2*r*a i)) fun i => width_pos (h i)
  refine (hm.scale (exp ((∑ i, Regular.f (2*r*a i)) / 2))).congr ?_ (mul_one _)
  intro w
  rw [centeredSquares,mul_sum,Finset.sum_div,Real.exp_sum,Real.exp_sum,stretch,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← centered_density (h i)]
  congr 1
  ring

lemma fee_upper (hx : x < 1) : Regular.f x ≤ x^2/(1-x) := by
  have h := sub_pos.mpr hx
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hi
  unfold Regular.f
  calc
    _ ≤ -x + ((1-x)⁻¹ - 1) := by linarith
    _ = _ := by field_simp; ring

end Chaos

end Subthree.Frob.Residual.Retain
