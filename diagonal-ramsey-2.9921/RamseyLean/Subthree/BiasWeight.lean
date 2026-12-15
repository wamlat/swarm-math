import Subthree.BiasTails

/-! Normalize the exponential weight of the Gaussian coordinate. Its first two moments are explicit. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable [IsProbabilityMeasure ν]

structure PairLaw (ν : Measure Ω) (N Z : Ω → ℝ) (v : ℝ) : Prop where
  count : Entire ν N
  regular : Entire ν Z
  nonneg : ∀ ω, 0 ≤ N ω
  variance : 0 ≤ v
  normal : ∀ t, mgf Z ν t = exp (v*t^2/2)

def weight (Z : Ω → ℝ) (v t : ℝ) (ω : Ω) := exp (t*Z ω) / exp (v*t^2/2)

omit [MeasurableSpace Ω] in
lemma weight_pos (Z : Ω → ℝ) (v t : ℝ) (ω : Ω) : 0 < weight Z v t ω :=
  div_pos (exp_pos _) (exp_pos _)

omit [IsProbabilityMeasure ν] in
lemma Entire.weight_lp (h : Entire ν Z) (v t : ℝ) : MemLp (weight Z v t) 2 ν := by
  unfold weight
  simp only [div_eq_mul_inv,mul_comm _ (exp _ )⁻¹]
  exact (h.exp_lp t).const_mul _

omit [IsProbabilityMeasure ν] in
lemma PairLaw.weight_mean (h : PairLaw ν N Z v) (t : ℝ) :
    ∫ ω, weight Z v t ω ∂ν = 1 := by
  unfold weight
  rw [integral_div,← mgf,h.normal,div_self (exp_pos _).ne']

omit [IsProbabilityMeasure ν] in
lemma PairLaw.weight_square (h : PairLaw ν N Z v) (t : ℝ) :
    ∫ ω, weight Z v t ω ^ 2 ∂ν = exp (v*t^2) := by
  simp only [weight,div_pow,sq (exp _),← exp_add,← add_mul]
  rw [integral_div,← mgf,h.normal,← exp_sub]
  congr 1
  ring

end Subthree.Frob.Loeb.Bias
