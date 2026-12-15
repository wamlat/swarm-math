import Subthree.Common

/-! The same comparison is made on every finite window. Fatou only
needs almost sure convergence along a single exhaustion. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real Filter MeasureTheory Compare
open scoped ENNReal Topology

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {B : ℕ → Window Ω M} {a : Model Ω M}

def Exhausts (B : ℕ → Window Ω M) (a : Model Ω M) (μ : Measure Ω) :=
  ∀ᵐ w ∂μ, ∀ j, Tendsto (fun n => error (B n) a j w) atTop (𝓝 0)

lemma Exhausts.limit (h : Exhausts B a μ) (T : Test) :
    ∀ᵐ w ∂μ, Tendsto (fun n => safe (B n) T a w) atTop (𝓝 (T.score (pair a w))) := by
  filter_upwards [h] with w hw
  have hp : Tendsto (fun n => penalty (B n) a w) atTop (𝓝 0) := by
    simpa [penalty] using (hw true).abs.add (hw false).abs
  have he := ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp hp.neg)
  simpa [safe, guarded, rest, Function.comp_def] using
    ENNReal.Tendsto.const_mul (a := T.score (pair a w)) he (Or.inl (by simp))

theorem Exhausts.compare (h : Exhausts B a μ) {T : Test} {P : ℝ}
    (hh : ∀ᶠ n in atTop, Paid (B n) μ a T P) :
    (∫⁻ z, T.score z ∂μ.map (pair a)) ≤ ENNReal.ofReal P := by
  have m (n : ℕ) : Measurable (safe (B n) T a) :=
    (meas_guarded T).comp (rest_meas _ _)
  rw [lintegral_map T.measurable (pair_meas a)]
  apply le_trans _ ((lintegral_liminf_le (μ := μ) (u := atTop) m).trans
    ((liminf_le_limsup).trans (limsup_le_of_le (h := hh))))
  exact le_of_eq (lintegral_congr_ae ((h.limit T).mono fun w hw => hw.liminf_eq.symm))

end Subthree.Poisson
