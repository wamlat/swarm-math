import Subthree.PointSpeed

/-! A single measurable limit works on any measure for which the sequence satisfies this distance bound. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
open Loeb
variable {F : ℕ → Ω → ℝ} {X : Ω → ℝ}

def finalValue (F : ℕ → Ω → ℝ) (ω : Ω) := limsup (fun n => F n ω) atTop

lemma finalValue_meas (hF : ∀ n, Measurable (F n)) : Measurable (finalValue F) :=
  Measurable.limsup hF

lemma speed_zero : Tendsto (fun n => ENNReal.ofReal (speed n)) atTop (𝓝 0) := by
  have ht : Tendsto speed atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht

lemma Fast.tendsto (h : Fast P F X) :
    Tendsto (fun n => eLpNorm (F n - X) 2 P) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds speed_zero
    (Eventually.of_forall fun _ => bot_le) (h.mono fun _ hi => hi.le)

theorem speed_limit (hF : ∀ n, MemLp (F n) 2 P)
    (t : ℕ) (h : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm (F (n+t) - F (m+t)) 2 P < ENNReal.ofReal (speed N + speed N)) :
    (∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (finalValue F ω))) ∧
    Tendsto (fun n => eLpNorm (F n - finalValue F) 2 P) atTop (𝓝 0) := by
  have hm := fun n => (hF (n+t)).aestronglyMeasurable
  have ht := Lp.ae_tendsto_of_cauchy_eLpNorm hm (by norm_num : (1:ℝ≥0∞) ≤ 2) speed_sum h
  have he : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (finalValue F ω)) := by
    filter_upwards [ht] with ω hω
    obtain ⟨x,hx⟩ := hω
    have hy := (tendsto_add_atTop_iff_nat (f := fun n => F n ω) t).mp hx
    rw [finalValue,hy.limsup_eq]
    exact hy
  refine ⟨he,(tendsto_add_atTop_iff_nat t).mp ?_⟩
  exact Lp.cauchy_tendsto_of_tendsto hm (finalValue F) speed_sum h
    (he.mono fun _ hw => hw.comp (tendsto_add_atTop_nat t))

end Subthree.Frob.Prefix
