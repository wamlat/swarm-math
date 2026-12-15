import Subthree.BiasDual

/-! A nonnegative variable with all exponential moments is independent of the Gaussian variable under the mixed cumulant recursion. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F]
  [IsProbabilityMeasure ν]

lemma linear_real (L : StrongDual ℝ ℝ) (x : ℝ) : L x = L 1 * x := by
  simpa only [smul_eq_mul,mul_one,one_mul,mul_comm x] using L.map_smul x (1 : ℝ)

theorem PairLaw.independent (h : PairLaw ν N Z v) (hm : Mixed (moments ν N Z) C) :
    IndepFun N Z ν := by
  apply indep_of_linear h.count.meas h.regular.meas
  intro L K
  simpa only [← linear_real L,← linear_real K] using h.linear hm (L 1) (K 1)

end Subthree.Frob.Loeb.Bias
