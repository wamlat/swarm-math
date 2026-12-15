import Subthree.StripIntegral

/-! The variation preserves total mass exactly and gives a
quadratic expression for the change of each selected moment. -/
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

lemma good_dir (he : S.Safe v c e) (x : Fin m → ℝ) :
    0 < S.endAt v e (direction x) :=
  (he _ ⟨fun j => (ratio_bound j x).1,fun j => (ratio_bound j x).2⟩).1

lemma shift_zero (h : S.Optimal d) :
    (∫ Y, S.shift v Y ∂S.level.law) = 0 := by
  let M := S.level.surface (S.balanced h)
  change (∫ Y, (S.center v - quadratic v Y)/2 ∂M.μ) = 0
  rw [integral_div,integral_sub (integrable_const _) (M.finite _),M.first]
  simp [center]

lemma delta_zero (h : S.Optimal d) (hc : 0 < c) (he : S.Safe v c e) :
    (∫ x, S.delta v c e x ∂stdLaw (Fin m)) = 0 := by
  have hi := S.delta_int v hc he
  change (∫ x, S.strip v c e (C.pair x).1 (C.pair x).2 ∂stdLaw (Fin m)) = _
  rw [C.integral (S.strip_meas v c e) hi]
  simp_rw [S.strip_constant v (S.good_dir v he _) c,S.Y_eq]
  rw [integral_const_mul,S.boundary (f := fun Y => e * S.shift v Y)
    (measurable_const.mul (S.shift_cont _).measurable),integral_const_mul,S.shift_zero v h]
  simp

theorem preserves (h : S.Optimal d) (hc : 0 < c) (he : S.Safe v c e) :
    (∫ x, (S.varied v hc he).K x ∂stdLaw (Fin m)) = d := by
  change (∫ x, C.lower S.r x + S.delta v c e x ∂stdLaw (Fin m)) = _
  rw [integral_add (C.lower_int _) (S.delta_int v hc he),S.delta_zero v h hc he,add_zero]
  exact h.2.1

lemma pulse_meas (e : ℝ) : Measurable (S.pulse v e) := by
  have h := (S.shift_cont v).measurable
  unfold pulse
  fun_prop

lemma change_square (hc : 0 < c) (he : S.Safe v c e) (i : Fin m) :
    (∫ x, S.delta v c e x * (x i)^2 ∂stdLaw (Fin m)) =
      c * (S.h * ∫ Y, S.alpha i * Y i * S.pulse v e Y ∂S.level.law) := by
  let f := fun q : Space m => S.strip v c e q.1 q.2 * (2*q.2*q.1 i/C.a i)
  have hm : Measurable f := (S.strip_meas v c e).mul (by fun_prop)
  have hx (x : Fin m → ℝ) : S.delta v c e x * (x i)^2 = f (C.pair x) := by
    rw [C.coord]
    rfl
  have hi := S.delta_sq v hc he i
  simp_rw [hx] at hi ⊢
  rw [C.integral hm hi]
  dsimp only [f]
  simp_rw [S.strip_square v (S.good_dir v he _) c i,S.Y_eq,S.square_eq]
  rw [integral_const_mul,S.boundary (f := fun Y => S.alpha i * Y i * S.pulse v e Y)
    ((measurable_const.mul (measurable_pi_apply i)).mul (S.pulse_meas _ _))]

lemma formula (r : TestRule m) (i : Fin m) :
    pick d r i = ((∫ x, r.K x ∂stdLaw (Fin m)) -
      (∫ x, r.K x * (x i)^2 ∂stdLaw (Fin m))) / d := by
  have he (x : Fin m → ℝ) : (1-(x i)^2)*r.K x = r.K x - r.K x*(x i)^2 := by ring
  simp only [pick,he,integral_sub (rule_int r) (rule_sq r i)]

theorem changed (h : S.Optimal d) (hc : 0 < c) (he : S.Safe v c e) (i : Fin m) :
    pick d (S.varied v hc he) i = S.w i -
      c*S.h/d * ∫ Y, S.alpha i * Y i * S.pulse v e Y ∂S.level.law := by
  have hm : (∫ x, S.rule.K x ∂stdLaw (Fin m)) = d := h.2.1
  have hs := S.change_square v hc he i
  simp_rw [S.delta_eq v hc he,sub_mul] at hs
  rw [integral_sub (rule_sq _ i) (rule_sq _ i)] at hs
  rw [← congrFun (S.moment h) i,formula,formula,S.preserves v h hc he,hm,sub_eq_iff_eq_add.mp hs]
  ring

end Shell
end Ellipsoid
end Subthree.Regular
