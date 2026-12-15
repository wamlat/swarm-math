import Subthree.BiasFactor

/-! Equality in law for real projections follows from matching exponential moments along each line. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}

variable [IsProbabilityMeasure ν]

theorem Entire.map_eq {Ω' : Type} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {Y : Ω' → ℝ} (h : Entire ν X) (hy : Measurable Y)
    (he : mgf X ν = mgf Y μ) : ν.map X = μ.map Y := by
  apply Measure.ext_of_complexMGF_eq h.meas.aemeasurable hy.aemeasurable
  funext z
  apply eqOn_complexMGF_of_mgf he
  have hu : integrableExpSet X ν = Set.univ := Set.eq_univ_of_forall h.exp_int
  simp only [hu,interior_univ,Set.mem_ofPred_eq,Set.mem_univ]

theorem PairLaw.linear (h : PairLaw ν N Z v) (hm : Mixed (moments ν N Z) C)
    (u t : ℝ) : ν.map (fun ω => u*N ω + t*Z ω) =
      (ν.prod ν).map (fun ω => u*N ω.1 + t*Z ω.2) := by
  apply ((h.count.scale u).add (h.regular.scale t)).map_eq
    ((measurable_const.mul (h.count.meas.comp measurable_fst)).add
      (measurable_const.mul (h.regular.meas.comp measurable_snd)))
  funext s
  simp only [mgf,Pi.add_apply,Pi.mul_apply,Function.comp_apply,mul_add,← mul_assoc,exp_add]
  rw [h.product hm,integral_prod_mul (fun ω => exp (s*u*N ω)) (fun ω => exp (s*t*Z ω))]
  rfl

end Subthree.Frob.Loeb.Bias
