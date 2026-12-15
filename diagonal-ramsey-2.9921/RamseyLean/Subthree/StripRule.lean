import Subthree.ShellStrip

/-! The corrected selector stays in the unit interval. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ}
namespace Ellipsoid
variable {C : Ellipsoid m}
namespace Shell
variable (S : Shell C)

open Box
variable {d : ℝ}

variable (v : Fin m → ℝ) {c e : ℝ}

def delta (c e : ℝ) := (fun q : Space m => S.strip v c e q.1 q.2) ∘ C.pair

lemma delta_meas (c e : ℝ) : Measurable (S.delta v c e) :=
  (S.strip_meas v c e).comp C.pair_meas

lemma corrected (hc : 0 < c) (he : S.Safe v c e) (x : Fin m → ℝ) :
    C.lower S.r x + S.delta v c e x ∈ Icc (0:ℝ) 1 := by
  let p := C.dir x
  let u := C.rad x
  let a := c*C.rho p S.r/C.rho p u
  let l := step S.r u
  let k := step (S.endAt v e p) u
  change l + a * (k-l) ∈ Icc (0:ℝ) 1
  have hl : l ∈ Icc (0:ℝ) 1 := step_range _ _
  have hk : k ∈ Icc (0:ℝ) 1 := step_range _ _
  by_cases h : k = l
  · simpa only [h,sub_self,mul_zero,add_zero] using hl
  have hp : p ∈ Icc (0:Fin m → ℝ) 1 :=
    ⟨fun i => (C.dir_range x i).1,fun i => (C.dir_range x i).2⟩
  obtain ⟨hu,hb⟩ := (he p hp).2 u h
  have ha : 0 ≤ a := div_nonneg (mul_pos hc (C.rho_pos p S.hr)).le (C.rho_pos p hu).le
  have ha' : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one (C.rho_pos p hu)).mpr hb)
  constructor
  · linarith only [mul_nonneg ha hk.1,mul_nonneg ha' hl.1]
  linarith only [mul_le_mul_of_nonneg_left hk.2 ha,mul_le_mul_of_nonneg_left hl.2 ha']

def varied (hc : 0 < c) (he : S.Safe v c e) : TestRule m :=
  ⟨fun x => C.lower S.r x + S.delta v c e x,
    (C.lower_meas _).add (S.delta_meas v c e),S.corrected v hc he⟩

lemma rule_int (r : TestRule m) : Integrable r.K (stdLaw (Fin m)) := by
  refine Integrable.of_bound r.meas.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (r.bound _).1]
  exact (r.bound _).2

lemma rule_sq (r : TestRule m) (i : Fin m) :
    Integrable (fun x => r.K x * (x i)^2) (stdLaw (Fin m)) := by
  let G := standardFrame m
  have hs : (∫ x, (x i)^2 ∂stdLaw (Fin m)) = 1 := by
    rw [← G.vector_law,integral_map G.vector_measurable.aemeasurable
      ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable]
    exact G.second_W i
  exact r.finite_mul measurable_id (Integrable.of_integral_ne_zero (hs.trans_ne one_ne_zero))

lemma delta_eq (hc : 0 < c) (he : S.Safe v c e) (x : Fin m → ℝ) :
    S.delta v c e x = (S.varied v hc he).K x - S.rule.K x := by
  exact (add_sub_cancel_left _ _).symm

lemma delta_int (hc : 0 < c) (he : S.Safe v c e) :
    Integrable (S.delta v c e) (stdLaw (Fin m)) := by
  have h := (rule_int (S.varied v hc he)).sub (rule_int S.rule)
  exact h.congr (ae_of_all _ (fun x => (S.delta_eq v hc he x).symm))

lemma delta_sq (hc : 0 < c) (he : S.Safe v c e) (i : Fin m) :
    Integrable (fun x => S.delta v c e x * (x i)^2) (stdLaw (Fin m)) := by
  simp_rw [S.delta_eq v hc he,sub_mul]
  exact (rule_sq (S.varied v hc he) i).sub (rule_sq S.rule i)

end Shell
end Ellipsoid
end Subthree.Regular
