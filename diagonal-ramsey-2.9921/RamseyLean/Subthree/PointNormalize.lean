import Subthree.PointLists

/-! Normalize a finite tuple intensity and the Poisson weights, including the zero rate case. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
open Ramsey
variable {M : Type} [MeasurableSpace M] {rate : ℝ}
  {t : Trial Ω M} {κ : Measure (Ω × M)} {ν : Measure M}

lemma poisson_sum (h : 0 ≤ rate) : ∑' n, poisson rate n = 1 := by
  have he (n : ℕ) : poisson rate n =
      ENNReal.ofReal (exp (-rate)) *
        (ENNReal.ofReal (1 / (n.factorial:ℝ)) * ENNReal.ofReal (rate ^ n)) := by
    rw [poisson,ENNReal.ofReal_pow h,ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_one,div_eq_mul_inv,div_eq_mul_inv,one_mul]
    ac_rfl
  simp_rw [he]
  rw [ENNReal.tsum_mul_left,Poisson.exp_series h,← ENNReal.ofReal_mul (exp_pos _).le,
    ← Real.exp_add,neg_add_cancel,Real.exp_zero,ENNReal.ofReal_one]

lemma probability_factor [Nonempty M] (ν : Measure M) [IsFiniteMeasure ν] :
    ∃ m : Measure M, IsProbabilityMeasure m ∧ ν Set.univ • m = ν := by
  by_cases h : ν Set.univ = 0
  · exact ⟨Measure.dirac (Classical.arbitrary M),inferInstance,by
      rw [h,zero_smul,(Measure.measure_univ_eq_zero.mp h)]⟩
  refine ⟨(ν Set.univ)⁻¹ • ν,⟨?_⟩,?_⟩
  · rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]
  rw [smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_smul]

lemma tuple_factor [Nonempty M] (ν : Measure M) [IsFiniteMeasure ν] (k : ℕ) :
    ∃ m : Measure (Fin k → M), IsProbabilityMeasure m ∧
      ENNReal.ofReal (ν.real Set.univ) ^ k • m = Measure.pi (fun _ => ν) := by
  obtain ⟨m,hm,he⟩ := probability_factor (Measure.pi (fun _ : Fin k => ν))
  rw [Measure.pi_univ,prod_const,card_univ,Fintype.card_fin] at he
  exact ⟨m,hm,by rw [ofReal_measureReal]; exact he⟩

end Subthree.Frob.Prefix
