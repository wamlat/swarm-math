import Subthree.BiasFlat

/-! Exponential integrability gives square integrability of powers and of all exponential weights. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}

structure Entire (ν : Measure Ω) (X : Ω → ℝ) : Prop where
  meas : Measurable X
  exp_int : ∀ t : ℝ, Integrable (fun ω => exp (t*X ω)) ν

lemma Entire.power (hx : Entire ν X) (n : ℕ) : Integrable (fun ω => X ω ^ n) ν :=
  integrable_pow_of_integrable_exp_mul one_ne_zero (hx.exp_int 1) (hx.exp_int (-1)) n

lemma Entire.lp (hx : Entire ν X) (n : ℕ) : MemLp (fun ω => X ω ^ n) 2 ν := by
  apply (memLp_two_iff_integrable_sq (hx.meas.pow_const n).aestronglyMeasurable).mpr
  simp_rw [← pow_mul]
  exact hx.power _

lemma Entire.exp_lp (hx : Entire ν X) (t : ℝ) :
    MemLp (fun ω => exp (t*X ω)) 2 ν := by
  apply (memLp_two_iff_integrable_sq (measurable_const.mul hx.meas).exp.aestronglyMeasurable).mpr
  simpa only [sq,Pi.mul_apply,← exp_add,← add_mul] using hx.exp_int (t+t)

lemma Entire.abs (hx : Entire ν X) : Entire ν (fun ω => |X ω|) :=
  ⟨continuous_abs.measurable.comp hx.meas,fun t => integrable_exp_mul_abs (hx.exp_int t) (hx.exp_int (-t))⟩

lemma Entire.add (hx : Entire ν X) (hy : Entire ν Y) :
    Entire ν (fun ω => X ω + Y ω) := by
  refine ⟨hx.meas.add hy.meas,fun t => ?_⟩
  simp only [mul_add,exp_add]
  exact (hx.exp_lp t).integrable_mul (hy.exp_lp t)

lemma Entire.scale (hx : Entire ν X) (c : ℝ) : Entire ν (fun ω => c * X ω) := by
  refine ⟨measurable_const.mul hx.meas,fun t => ?_⟩
  simp only [← mul_assoc]
  exact hx.exp_int _

end Subthree.Frob.Loeb.Bias
