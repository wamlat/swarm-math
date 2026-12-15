import Subthree.MovingEndpoint

/-! The loss in each Gaussian second moment is a boundary
integral. The proof evaluates the same derivative in two ways. -/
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

lemma radial_slope_at_one (i : Fin m) (p : Fin m → ℝ) :
    C.radialSlope S.r i 1 p =
      -(C.a i * (C.rho p S.r * S.square p i)) := by
  simp only [radialSlope,endpoint,changeEnd,ratioScale,one_pow,sub_self,zero_mul,add_zero,
    div_one,square]
  have := C.pos i
  field_simp

lemma moved_one (i : Fin m) : C.moved S.r i 1 = C.mass S.r := by
  have he (x : Fin m → ℝ) : stretch i 1 x = x := by
    ext j
    simp [stretch,Rescale.diagonal,scales]
  simp only [moved,he,mass]

lemma derivative_boundary (hd : 0 < C.mass S.r) (i : Fin m) :
    HasDerivAt (C.moved S.r i)
      (-(C.a i * (S.h * (S.alpha i * ∫ Y, Y i ∂S.level.law)))) 1 := by
  let F := C.radialMass S.r i
  let G := fun b x => C.radialSlope S.r i b (direction x)
  have hi : Integrable (F 1) (stdLaw (Fin m)) := by
    apply Integrable.of_integral_ne_zero
    unfold F
    rw [← C.radialMass_eq _ _ zero_lt_one,S.moved_one]
    exact hd.ne'
  obtain ⟨B,hB⟩ := C.radialSlope_bound S.hr i
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdLaw (Fin m)) (F := F) (F' := G) (bound := fun _ => B)
    (Icc_mem_nhds (by norm_num : (1/2:ℝ) < 1) (by norm_num : (1:ℝ) < 2))
    (Eventually.of_forall fun b => (C.radialMass_meas _ _ b).aestronglyMeasurable) hi
    ((C.radialSlope_meas _ _ 1).comp direction_meas).aestronglyMeasurable
    (ae_of_all _ (fun x b hb => hB b hb x)) (integrable_const _)
    (ae_of_all _ (fun x b hb => C.radialMass_deriv S.hr i
      (lt_of_lt_of_le (by norm_num) hb.1) x))
  have he : (∫ x, G 1 x ∂stdLaw (Fin m)) =
      -(C.a i * (S.h * (S.alpha i * ∫ Y, Y i ∂S.level.law))) := by
    simp only [G,S.radial_slope_at_one,integral_neg,integral_const_mul,S.density_square]
  rw [← he]
  refine h.2.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds zero_lt_one] with b hb
  exact C.radialMass_eq _ _ hb

theorem deficit_eq (hd : 0 < C.mass S.r) (i : Fin m) :
    C.deficit S.r i = S.w i * S.h * ∫ Y, Y i ∂S.level.law := by
  have he := neg_inj.mp ((C.derivative_density S.r i).unique (S.derivative_boundary hd i))
  rw [he,S.w_eq]
  ring

lemma mean_pos (i : Fin m) : 0 < ∫ Y, Y i ∂S.level.law := by
  have h := S.level.support.mono fun Y h => (h.1 i).le
  refine lt_of_le_of_ne (integral_nonneg_of_ae h) fun he => ?_
  obtain ⟨Y,hp,hz⟩ := (S.level.support.and
    ((integral_eq_zero_iff_of_nonneg_ae h (S.level.finite i)).mp he.symm)).exists
  exact (hp.1 i).ne' hz

theorem deficit_pos (hd : 0 < C.mass S.r) (i : Fin m) : 0 < C.deficit S.r i := by
  rw [S.deficit_eq hd]
  exact mul_pos (mul_pos (S.w_pos _) S.h_pos) (S.mean_pos i)

end Shell
end Ellipsoid
end Subthree.Regular
