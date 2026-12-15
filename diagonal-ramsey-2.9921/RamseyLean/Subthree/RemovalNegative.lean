import Subthree.RemovalJump

/-! A signed density is nonnegative if its integral on each negative set of an almost everywhere convergent approximation is nonnegative. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
open Ramsey Compare
variable {M : Type} [MeasurableSpace M] {τ : Trial Ω M} {κ : Measure (Ω × M)}
  {Λ : Measure M} {a : Ramsey.Model Ω Space} {j : Bool} {t : ℝ}
variable {u : ℕ → Space → ℝ} {f : Space → ℝ}

def below (f : Space → ℝ) := {y | f y < 0}

lemma below_meas (hf : Measurable f) : MeasurableSet (below f) :=
  measurableSet_lt hf measurable_const

lemma below_tendsto {y : Space} (ht : Tendsto (fun m => u m y) atTop (𝓝 (f y))) :
    Tendsto (fun m => (below (u m)).indicator (fun x => -f x) y)
      atTop (𝓝 (max (-f y) 0)) := by
  rcases lt_trichotomy (f y) 0 with h|h|h
  · rw [max_eq_left (neg_nonneg.mpr h.le)]
    exact tendsto_const_nhds.congr' ((ht.eventually (gt_mem_nhds h)).mono fun m hm =>
      (Set.indicator_of_mem (show y ∈ below (u m) from hm) (fun x => -f x)).symm)
  · simp [Set.indicator,h]
  rw [max_eq_right (neg_nonpos.mpr h.le)]
  exact tendsto_const_nhds.congr' ((ht.eventually (lt_mem_nhds h)).mono fun m hm =>
    (Set.indicator_of_notMem (show y ∉ below (u m) from not_lt.mpr hm.le) (fun x => -f x)).symm)

theorem sign_of_below {ν : Measure Space} (hu : ∀ m, Measurable (u m))
    (ht : ∀ᵐ y ∂ν, Tendsto (fun m => u m y) atTop (𝓝 (f y)))
    (hf : Integrable f ν) (hn : ∀ m, 0 ≤ ∫ y in below (u m), f y ∂ν) :
    ∀ᵐ y ∂ν, 0 ≤ f y := by
  have hc := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun m => (below (u m)).indicator (fun x => -f x))
    (f := fun y => max (-f y) 0) (fun x => ‖f x‖)
    (fun m => (hf.neg.indicator (below_meas (hu m))).aestronglyMeasurable) hf.norm
    (fun m => Eventually.of_forall fun y => by
      by_cases h : y ∈ below (u m) <;> simp [h]) (ht.mono fun _ h => below_tendsto h)
  have he := le_of_tendsto hc (b := 0) (Eventually.of_forall fun m => by
    rw [integral_indicator (below_meas (hu m)),integral_neg]
    exact neg_nonpos.mpr (hn m))
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => le_max_right _ _) hf.neg_part).mp
    (he.antisymm (integral_nonneg fun _ => le_max_right _ _))
  filter_upwards [hz] with y hy
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq hy)

end Subthree.Frob.Prefix
