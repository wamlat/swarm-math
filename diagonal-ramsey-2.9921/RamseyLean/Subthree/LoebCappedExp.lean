import Subthree.LoebMgfConvergence

/-! A fixed cap gives bounded continuous tests. Their expectations pass to almost sure limits. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}

def cappedExp (t : ℝ) (k : ℕ) (x : ℝ) := exp (min (t*x) k)

lemma capped_meas (t : ℝ) (k : ℕ) : Measurable (cappedExp t k) := by
  unfold cappedExp
  fun_prop

lemma capped_bound (t : ℝ) (k : ℕ) (x : ℝ) :
    ‖cappedExp t k x‖ ≤ exp k := by
  rw [cappedExp,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (min_le_right _ _)

lemma capped_int (hx : Measurable X) (t : ℝ) (k : ℕ) :
    Integrable (fun ω => cappedExp t k (X ω)) ν :=
  (integrable_const (exp (k:ℝ))).mono' ((capped_meas _ _).comp hx).aestronglyMeasurable
    (Eventually.of_forall fun _ => capped_bound _ _ _)

theorem capped_converges (hm : ∀ n, Measurable (F n))
    (hl : ∀ᵐ ω ∂ν, Tendsto (fun n => F n ω) atTop (𝓝 (X ω))) (t : ℝ) (k : ℕ) :
    Tendsto (fun n => ∫ ω, cappedExp t k (F n ω) ∂ν) U
      (𝓝 (∫ ω, cappedExp t k (X ω) ∂ν)) := by
  have hc : Continuous (cappedExp t k) := by unfold cappedExp; fun_prop
  exact (tendsto_integral_of_dominated_convergence (fun _ => exp (k:ℝ))
    (fun n => ((capped_meas t k).comp (hm n)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun _ => capped_bound _ _ _)
    (hl.mono fun ω hw => (hc.tendsto (X ω)).comp hw)).mono_left (fun _ hh => Ultra.large hh)

end Subthree.Frob.Loeb
