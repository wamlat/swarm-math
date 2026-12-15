import Subthree.LevelRotation

/-! The angular identity for the actual level law. Hence a positive
level with equal means and nonpositive curvature can only occur at
equal weights. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ} {w : Fin m → ℝ}
namespace Level
open Rescale.Cut
variable (L : Level w) {s : Finset (Fin m)} {i : Fin m} {y : ℝ}

open Tilt

theorem angular (h : L.Balanced) : (L.surface h).Angular := by
  intro i y s k hs hxy hk
  have hi : i ∉ s := fun hi => hxy.ne ((hs i).mp hi)
  have hw : ∀ j ∈ s, w j = y := fun j hj => (hs j).mp hj
  let c := rate (w i) y
  have hy := (L.pos i).trans hxy
  have hc : 0 < c := half_pos (sub_pos.mpr (one_div_lt_one_div_of_lt (L.pos i) hxy))
  let T := Surface.part w i s y
  have hm : Measurable T := Surface.part_meas
  have hiT : Integrable T L.law := (L.surface h).finite _
  have hp : ∀ᵐ Y ∂L.law, 0 < T Y := (L.surface h).part_pos hxy
  have hpi : Integrable (fun Y => portion k c (T Y)) L.law := by
    refine hiT.mono ((measurable_portion k c).comp hm).aestronglyMeasurable ?_
    filter_upwards [hp] with Y hY
    have hr := (Angular.beta k).range (mul_pos hc hY)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hY,portion,
      abs_of_pos (mul_pos hY hr.lo)]
    exact mul_le_of_le_one_right hY.le (by linarith only [hr.half])
  have hz :
      (∫ Y, w i * Y i - portion k c (T Y) ∂L.law) = 0 := by
    have hn : Measurable (fun Y : Fin m → ℝ => w i * Y i - portion k c (T Y)) :=
      (measurable_const.mul (measurable_pi_apply _)).sub ((measurable_portion _ _).comp hm)
    refine L.vanish hi hw hy hk hn (fun t b => t*b - portion k c t)
      ((measurable_fst.mul measurable_snd).sub ((measurable_portion _ _).comp measurable_fst))
      (Angular.linear_test k c) ?_
    intro Y t b ht hb
    rw [hb,ht]
  rw [integral_sub ((L.finite _).const_mul _) hpi,integral_const_mul,h i,mul_comm (w i)] at hz
  exact (sub_eq_zero.mp hz).symm

theorem equal (h : L.Balanced) (hm : Negative (L.surface h).D) (i j : Fin m) :
    w i = w j := Surface.equal (L.critical h hm) (L.angular h) i j

end Level
end Subthree.Regular
