import Subthree.LoebCappedExp

/-! Increasing the cap recovers the extended exponential integral, even when the latter is infinite. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}

theorem uncapped_limit (hx : Measurable X) (t : ℝ) :
    Tendsto (fun k => ENNReal.ofReal (∫ ω, cappedExp t k (X ω) ∂ν)) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (exp (t*X ω)) ∂ν)) := by
  have he (k : ℕ) := ofReal_integral_eq_lintegral_ofReal (capped_int (ν := ν) hx t k)
    (Eventually.of_forall fun _ => (exp_pos _).le)
  simp_rw [he]
  apply lintegral_tendsto_of_tendsto_of_monotone
  · exact fun k => ((capped_meas t k).comp hx).ennreal_ofReal.aemeasurable
  · apply Eventually.of_forall
    intro ω i j hij
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (min_le_min le_rfl (Nat.cast_le.mpr hij)))
  apply Eventually.of_forall
  intro ω
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (t * X ω))]
    with k hk
  rw [cappedExp,min_eq_left hk]

lemma capped_tail (hq : 1 < q) (k : ℕ) (t x : ℝ) :
    exp (t*x) ≤ cappedExp t k x + exp (-((q-1)*k)) * exp (q*t*x) := by
  rcases le_total (t*x) (k:ℝ) with hl | hl
  · rw [cappedExp,min_eq_left hl]
    exact le_add_of_nonneg_right (by positivity)
  apply le_add_of_nonneg_of_le (exp_pos _).le
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hq.le)]

end Subthree.Frob.Loeb
