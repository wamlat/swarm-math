import Subthree.PointResidual

/-! A window sum is the ordinary compensated sum of the jump with the corresponding indicator. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}
open Loeb
variable {Λ : Measure Space}

lemma Paths.Law.supported (hp : D.Law P) (r : ℕ) (hs : MeasurableSet S)
    (hm : Measurable f) (hi : MemLp f 2 (D.intensity P)) :
    Supported (D.intensity P) r ((visible r ∩ S).indicator f) := by
  have ht := (visible_meas r).inter hs
  have := hp.restrict_finite r S
  exact ⟨hm.indicator ht,fun y hy => Set.indicator_of_notMem (fun he => hy he.1) _,
    (integrable_indicator_iff ht).mpr ((hi.restrict _).integrable (by norm_num)),
    hi.indicator ht.nullMeasurableSet⟩

lemma Paths.center_eq (D : Paths Ω) (P : Measure Ω) (r : ℕ) (hs : MeasurableSet S)
    (f : Space → ℝ) :
    D.center P r S f = D.compensate P r ((visible r ∩ S).indicator f) := by
  funext ω
  rw [center,compensate,Pi.sub_apply,integral_indicator ((visible_meas r).inter hs)]
  congr 1
  rw [total,total,members_all]
  have he : D.members r S ω = (range (D.data ω r).size).filter
      (fun i => D.track i ω ∈ visible r ∩ S) := by
    ext i
    rw [mem_members,mem_filter,mem_range,← D.visible_iff]
    tauto_set
  rw [he,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : D.track i ω ∈ visible r ∩ S
  · rw [ite_eq_left hi,Set.indicator_of_mem hi]
  rw [ite_eq_right hi,Set.indicator_of_notMem hi]

end Subthree.Frob.Prefix
