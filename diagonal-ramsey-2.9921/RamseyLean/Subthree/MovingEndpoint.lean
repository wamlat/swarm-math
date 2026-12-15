import Subthree.RadialPrimitive

/-! The moved mass is an angular integral with one varying
endpoint in each direction. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ}
namespace Ellipsoid
variable (C : Ellipsoid m)

def radialMass (r : ℝ) (i : Fin m) (b : ℝ) (x : Fin m → ℝ) :=
  C.primitive (direction x) (endpoint r (direction x i) b)

def radialSlope (r : ℝ) (i : Fin m) (b : ℝ) (p : Fin m → ℝ) :=
  C.rho p (endpoint r (p i) b) * changeEnd r (p i) b

lemma radialMass_meas (r : ℝ) (i : Fin m) (b : ℝ) : Measurable (C.radialMass r i b) := by
  have hm : Measurable (fun x : Fin m → ℝ => endpoint r (direction x i) b) := by
    exact measurable_const.div (measurable_const.add (measurable_const.mul
      (show Measurable (fun x : Fin m → ℝ => direction x i) from ratio_meas i)))
  exact C.primitive_meas.comp (f := fun x => (direction x,endpoint r (direction x i) b))
    (direction_meas.prodMk hm)

lemma radialSlope_meas (r : ℝ) (i : Fin m) (b : ℝ) : Measurable (C.radialSlope r i b) := by
  unfold radialSlope rho rate endpoint changeEnd ratioScale
  fun_prop

lemma radialMass_eq (r : ℝ) (i : Fin m) {b : ℝ} (hb : 0 < b) :
    C.moved r i b = ∫ x, C.radialMass r i b x ∂stdLaw (Fin m) := by
  let f := fun q : Space m => step (endpoint r (q.1 i) b) q.2
  have hm : Measurable f := Measurable.ite
    (measurableSet_le measurable_snd (by unfold endpoint ratioScale; fun_prop))
    measurable_const measurable_const
  have he (x : Fin m → ℝ) : C.lower r (stretch i b x) = f (C.pair x) := by
    unfold lower f pair step endpoint
    simp only [C.stretch_rad,le_div_iff₀ (ratioScale_pos hb (C.dir_range x i)),mul_comm (C.rad x)]
    rfl
  have hi : Integrable (fun x => f (C.pair x)) (stdLaw (Fin m)) := by
    apply Integrable.of_bound (hm.comp C.pair_meas).aestronglyMeasurable 1
    filter_upwards with x
    rw [Function.comp_apply,← he]
    exact C.lower_bound _ _
  unfold moved
  simp_rw [he]
  exact C.integral hm hi

lemma radialMass_deriv {r : ℝ} (hr : 0 < r) (i : Fin m) {b : ℝ} (hb : 0 < b)
    (x : Fin m → ℝ) : HasDerivAt (fun u => C.radialMass r i u x)
      (C.radialSlope r i b (direction x)) b := by
  have he : 0 < endpoint r (direction x i) b :=
    div_pos hr (ratioScale_pos hb (ratio_bound i x))
  exact (C.at_end (direction x) he).comp b (end_deriv r hb (ratio_bound i x))

lemma radialSlope_bound {r : ℝ} (hr : 0 < r) (i : Fin m) :
    ∃ B : ℝ, ∀ b ∈ Icc (1/2:ℝ) 2, ∀ x : Fin m → ℝ, ‖C.radialSlope r i b (direction x)‖ ≤ B := by
  let K := Icc (0 : Fin m → ℝ) 1 ×ˢ Icc (1/2:ℝ) 2
  have hc : ContinuousOn (fun q : Space m => C.radialSlope r i q.2 q.1) K := by
    intro q hq
    have hp := ratioScale_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hq.2.1)
      (show q.1 i ∈ Icc (0:ℝ) 1 from ⟨hq.1.1 i,hq.1.2 i⟩)
    have hg : 0 < endpoint r (q.1 i) q.2 := div_pos hr hp
    have he : ContinuousAt (fun y : Space m => endpoint r (y.1 i) y.2) q :=
      continuousAt_const.div (by unfold ratioScale; fun_prop) hp.ne'
    have hu : ContinuousAt (fun y : Space m => changeEnd r (y.1 i) y.2) q :=
      ContinuousAt.div (by fun_prop) (by unfold ratioScale; fun_prop) (sq_pos_of_pos hp).ne'
    have ha : ContinuousAt (fun y : Space m => C.rate y.1) q := by unfold rate; fun_prop
    have hh : ContinuousAt (fun y : Space m => (endpoint r (y.1 i) y.2)^((m:ℝ)/2-1)) q :=
      he.rpow_const (.inl hg.ne')
    exact (((continuousAt_const.mul (ha.neg.mul he).rexp).mul hh).mul hu).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨B,fun b hb x => hB (direction x,b)
    ⟨⟨fun j => (ratio_bound j x).1,fun j => (ratio_bound j x).2⟩,hb⟩⟩

end Ellipsoid
end Subthree.Regular
