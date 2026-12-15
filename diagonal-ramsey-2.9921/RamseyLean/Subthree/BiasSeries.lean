import Subthree.BiasFirst

/-! A square integrable multiplier can be carried through the full exponential series. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}

lemma exp_sum (x : ℝ) : HasSum (fun n : ℕ => x^n / n.factorial) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma exp_mul_sum (t x a : ℝ) :
    HasSum (fun n : ℕ => (t^n / n.factorial)*(a*x^n)) (a*exp (t*x)) := by
  apply ((exp_sum (t*x)).mul_left a).congr_fun
  intro n
  rw [mul_pow]
  ring

lemma exp_sum_norm (t x a : ℝ) (n : ℕ) :
    ‖(t^n / n.factorial)*(a*x^n)‖ =
      (|t|^n / n.factorial)*(|a| * |x|^n) := by
  simp only [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,Nat.abs_cast]

theorem Entire.weighted_sum (hx : Entire ν X) (hy : MemLp Y 2 ν) (t : ℝ) :
    HasSum (fun n : ℕ => (t^n / n.factorial)*(∫ ω, Y ω*X ω^n ∂ν))
      (∫ ω, Y ω*exp (t*X ω) ∂ν) := by
  let F := fun (n : ℕ) (ω : Ω) => (t^n / n.factorial)*(Y ω*X ω^n)
  let B := fun (n : ℕ) (ω : Ω) => (|t|^n / n.factorial)*(|Y ω| * |X ω|^n)
  have hm (n) : Integrable (F n) ν := (hy.integrable_mul (hx.lp n)).const_mul _
  have hb (ω) : HasSum (fun n => B n ω) (|Y ω| * exp (|t| * |X ω|)) :=
    exp_mul_sum _ _ _
  have hi : Integrable (fun ω => ∑' n, B n ω) ν := by
    simp_rw [fun ω => (hb ω).tsum_eq]
    exact hy.norm.integrable_mul (hx.abs.exp_lp _)
  have ht := hasSum_integral_of_dominated_convergence (μ := ν) (F := F)
    (f := fun ω => Y ω*exp (t*X ω)) B (fun n => (hm n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun ω => (exp_sum_norm _ _ _ _).le)
    (Eventually.of_forall fun ω => (hb ω).summable) hi
    (Eventually.of_forall fun _ => exp_mul_sum _ _ _)
  exact ht.congr_fun fun _ => (integral_const_mul _ _).symm

end Subthree.Frob.Loeb.Bias
