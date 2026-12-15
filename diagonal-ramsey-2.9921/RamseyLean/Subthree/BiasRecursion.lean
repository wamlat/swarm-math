import Subthree.BiasComparison

/-! In the recursion for tilted moments only the last summand uses the previous moment. Its coefficient is the first moment. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {M K : ℕ → ℝ → ℝ}

structure Recursion (M K : ℕ → ℝ → ℝ) : Prop where
  base : ∀ t, M 0 t = 1
  coefficients : ∀ j, QuadForm (K j)
  step : ∀ n t, M (n+1) t =
    ∑ j ∈ range (n+1), ((n.choose j:ℝ) * K (n-j) t) * M j t

lemma Recursion.first (h : Recursion M K) : M 1 = K 0 := by
  funext t
  simpa only [Nat.zero_add,sum_range_one,Nat.choose_zero_right,Nat.cast_one,one_mul,h.base,mul_one,
    Nat.sub_zero] using h.step 0 t

lemma Recursion.quadratic (h : Recursion M K) (n : ℕ)
    (hh : ∀ j, j ≤ n → Flat (M j) ∨ Flat (K (n-j)) ∧ QuadForm (M j)) :
    QuadForm (M (n+1)) := by
  rw [funext (h.step n)]
  apply QuadForm.sum (F := fun j t => ((n.choose j:ℝ) * K (n-j) t) * M j t)
  intro j hj
  have hf := hh j (Nat.le_of_lt_succ (mem_range.mp hj))
  rcases hf with hf|⟨hf,hm⟩
  · exact (QuadForm.const_mul (f := fun _ => (n.choose j:ℝ)) (fun _ => rfl) (h.coefficients _)).mul_const hf
  exact QuadForm.const_mul (f := fun t => (n.choose j:ℝ) * K (n-j) t)
    (fun t => congrArg ((n.choose j:ℝ) * ·) (hf t)) hm

end Subthree.Frob.Loeb.Bias
