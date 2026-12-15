import Subthree.LoebCappedBounds

/-! An almost sure limit with converging second moments has the complete transform below the first pole. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}

def MatchesSpectrum (μ : Measure ℝ) (V : ℝ) (c : ℕ → ℝ) :=
  ∀ t : ℝ, c 0*t < 1 →
    (∫⁻ x, ENNReal.ofReal (exp (t*x)) ∂μ) = ENNReal.ofReal (exp (logValue V c t))

theorem limit_transform (L : ∀ n, OrderedLaw ν (F n)) (hx : Measurable X)
    (hl : ∀ᵐ ω ∂ν, Tendsto (fun n => F n ω) atTop (𝓝 (X ω)))
    (hd : Tendsto (fun n => second ν (F n)) U (𝓝 V)) :
    ∃ c, AtomBound V c ∧ MatchesSpectrum (ν.map X) V c := by
  obtain ⟨c,h,hr⟩ := extract_sizes (fun n => (L n).budget) hd
  refine ⟨c,h,fun t ht => ?_⟩
  obtain ⟨q,hq,hqt⟩ := larger_param ht
  rw [lintegral_map (by fun_prop) hx]
  exact identify_transform (fun n => (L n).meas) hx hl hq
    (transform_limit L h hd hr ht) (transform_limit L h hd hr hqt)

end Subthree.Frob.Loeb
