import Subthree.LikelihoodReadingProducts

/-! Expectation bounds for absolute values of finite linear combinations. -/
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
variable {f₁ f₂ : Ω → ℝ} {M N : ℝ}

lemma Upper.total {F : A → Ω → ℝ} {C : A → ℝ} (h : ∀ i, Upper μ (F i) (C i)) :
    Upper μ (fun w => ∑ i, F i w) (∑ i, C i) := by
  have hi (i : A) (_ : i ∈ univ) := (h i).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_le_sum fun i _ => (h i).2

lemma Upper.linear {F : A → Ω → ℝ} {C c : A → ℝ} (h : ∀ i, Upper μ (fun w => |F i w|) (C i))
    (hm : ∀ i, Measurable (F i)) (hM : 0 ≤ M) (hc : ∀ i, |c i| ≤ M) :
    Upper μ (fun w => |∑ i, c i * F i w|) (∑ i, M * C i) := by
  have ht := Upper.total (F := fun i w => M * |F i w|) fun i => (h i).scale hM
  apply ht.mono (by fun_prop) (fun _ => abs_nonneg _)
  intro w
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)

end Chaos

end Subthree.Frob.Residual.Retain
