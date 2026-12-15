import Subthree.Comparison

/-! The common supporting line in (3.2). Its positive part is integrable
under just a first moment. The tested exponential minimum may be infinite. -/
noncomputable section
namespace Subthree.Compare
open Real MeasureTheory Filter
open scoped ENNReal

lemma line {s a b : ℝ} (hs : 0 < s) (he : s*(1+b-a) = 1) (x : ℝ) :
    exp a * (1+x-a) ≤ min (exp x) (exp (a-s*b-log s) * exp (s*x)) := by
  apply le_min
  · have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-a)) (exp_pos a).le
    rw [← exp_add,add_sub_cancel] at hh
    linarith only [hh]
  · rw [← exp_add, show a-s*b-log s+s*x = a+s*(x-b)-log s by ring,exp_sub,exp_log hs,
      exp_add,le_div_iff₀ hs,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith only [he,Real.add_one_le_exp (s*(x-b))]

theorem tangent {T : Test} {a b : ℝ} (hu : T.u = 1)
    (hv : T.v = exp (a-T.s*b-log T.s)) (hs : 0 < T.s) (he : T.s*(1+b-a) = 1)
    (ρ : Measure Plane) [IsProbabilityMeasure ρ] (hi : Integrable Prod.fst ρ)
    (hm : ∫ z, z.1 ∂ρ = 0) (hz : ∀ᵐ z ∂ρ, z.2 = 0) :
    ENNReal.ofReal (exp a*(1-a)) ≤ ∫⁻ z, T.score z ∂ρ := by
  let f : Plane → ℝ := fun z => exp a * ((1-a)+z.1)
  have hif : Integrable f ρ := ((integrable_const _).add hi).const_mul _
  have ef : ∫ z, f z ∂ρ = exp a*(1-a) := by
    unfold f
    rw [integral_const_mul,integral_add (integrable_const _) hi,hm,integral_const]
    simp
  have hp : Integrable (fun z => max (f z) 0) ρ := hif.pos_part
  rw [← ef]
  apply (ENNReal.ofReal_mono (integral_mono hif hp (fun z => le_max_left _ _))).trans
  rw [ofReal_integral_eq_lintegral_ofReal hp (Eventually.of_forall fun z => le_max_right _ _)]
  apply lintegral_mono_ae
  filter_upwards [hz] with z hz
  unfold Test.score Test.red Test.blue f
  rw [hz,mul_zero,add_zero,add_zero,hu,one_mul,hv]
  apply ENNReal.ofReal_mono
  apply max_le
  · rw [show 1-a+z.1=1+z.1-a by ring]
    exact line hs he _
  · exact le_min (exp_pos _).le (mul_pos (exp_pos _) (exp_pos _)).le

lemma mapped {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {q : Measure X} [IsProbabilityMeasure q] {f : X → Y} (hf : Measurable f) :
    IsProbabilityMeasure (q.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem Budget.tangent_lower {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
    (B : Budget) (A : Ramsey.Model Ω M) (q : Measure Ω) [IsProbabilityMeasure q]
    {a b : ℝ} (hu : B.u = 1) (hv : B.v = exp (a-B.s*b-log B.s))
    (hs : 0 < B.s) (he : B.s*(1+b-a) = 1)
    (hi : Integrable Prod.fst (independent (q.map (pair A))))
    (hm : ∫ z, z.1 ∂independent (q.map (pair A)) = 0)
    (hz : ∀ᵐ z ∂independent (q.map (pair A)), z.2 = 0)
    (hgap : B.P+B.Q < exp a*(1-a)) : B.Lower A q := by
  let ρ := q.map (pair A)
  let : IsProbabilityMeasure ρ := mapped (pair_meas A)
  let : IsProbabilityMeasure (independent ρ) := by
    unfold independent
    let : IsProbabilityMeasure (ρ.map Prod.fst) :=
      mapped measurable_fst
    let : IsProbabilityMeasure (ρ.map Prod.snd) :=
      mapped measurable_snd
    infer_instance
  apply lt_of_lt_of_le _ (tangent (T := B.toTest) hu hv hs he (independent ρ) hi hm hz)
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (add_nonneg B.hP B.hQ) hgap)).mpr hgap

end Subthree.Compare

