import Subthree.LoebSpectrumLimit

/-! Mean-square convergence controls both convergence in measure and convergence of second moments. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}

omit [IsProbabilityMeasure ν] in
lemma second_toLp (hx : MemLp X 2 ν) : second ν X = ‖hx.toLp X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp] with ω h
  rw [Real.inner_apply,h,sq]

omit [IsProbabilityMeasure ν] in
theorem square_error (hf : ∀ n, MemLp (F n) 2 ν) (hx : MemLp X 2 ν)
    (h : Tendsto (fun n => second ν (F n - X)) atTop (𝓝 0)) :
    TendstoInMeasure ν F atTop X ∧
    Tendsto (fun n => second ν (F n)) atTop (𝓝 (second ν X)) := by
  have ht : Tendsto (fun n => ‖((hf n).sub hx).toLp (F n - X)‖) atTop (𝓝 0) := by
    simpa only [second_toLp ((hf _).sub hx),sqrt_sq (norm_nonneg _),sqrt_zero] using h.sqrt
  constructor
  · apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    simpa only [Lp.norm_toLp, ENNReal.ofReal_toReal ((hf _).sub hx).eLpNorm_ne_top,
      ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
  have hv : Tendsto (fun n => (hf n).toLp (F n)) atTop (𝓝 (hx.toLp X)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact ht.congr fun n => congrArg norm ((hf n).toLp_sub hx)
  simpa only [second_toLp hx,second_toLp (hf _)] using hv.norm.pow 2

end Subthree.Frob.Loeb
