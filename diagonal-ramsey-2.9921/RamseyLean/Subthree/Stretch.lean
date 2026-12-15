import Subthree.EllipsoidShell

/-! Increase the scale of one Gaussian coordinate. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ}
namespace Ellipsoid
variable (C : Ellipsoid m)

def scales (i : Fin m) (b : ℝ) (j : Fin m) := if j = i then b else 1
def stretch (i : Fin m) (b : ℝ) := Rescale.diagonal (scales i b)
def moved (r : ℝ) (i : Fin m) (b : ℝ) :=
  ∫ x, C.lower r (stretch i b x) ∂stdLaw (Fin m)

lemma scales_pos {b : ℝ} (hb : 0 < b) (i j : Fin m) : 0 < scales i b j := by
  unfold scales; split <;> positivity

lemma scales_weight (i : Fin m) (b : ℝ) (x : Fin m → ℝ) :
    (∏ j, Rescale.weight (scales i b j) (x j)) = Rescale.weight b (x i) := by
  rw [Finset.prod_eq_single i]
  · simp [scales]
  · intro j _ hj
    simp [scales,hj,Rescale.weight]
  simp

theorem moved_eq (r : ℝ) (i : Fin m) {b : ℝ} (hb : 0 < b) :
    C.moved r i b = ∫ x, Rescale.weight b (x i) * C.lower r x ∂stdLaw (Fin m) := by
  have hm : Measurable (fun x : Fin m → ℝ => Rescale.weight b (x i)) :=
    (weight_meas b).comp (measurable_pi_apply _)
  rw [moved,stretch,← integral_map (diagonal_meas _).aemeasurable
    (C.lower_meas r).aestronglyMeasurable,Rescale.joint (scales_pos hb i)]
  simp_rw [scales_weight]
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (weight_pos hb _).le,smul_eq_mul]

lemma stretch_rad (i : Fin m) (b : ℝ) (x : Fin m → ℝ) :
    C.rad (stretch i b x) = (1+(b^2-1)*C.dir x i) * C.rad x := by
  have he (j : Fin m) : C.a j * (stretch i b x j)^2 =
      C.a j * (x j)^2 + if j = i then (b^2-1) * (C.a i * (x i)^2) else 0 := by
    by_cases hj : j = i
    · subst j
      simp only [stretch,Rescale.diagonal,scales,↓reduceIte]
      ring
    simp [stretch,Rescale.diagonal,scales,hj]
  rw [add_mul,one_mul,mul_assoc,C.dir_mul,C.radial,C.radial]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]
  ring

def slope (b z : ℝ) :=
  -(b^2)⁻¹ * exp (-((b^2)⁻¹-1)*(z/2)) +
    b⁻¹ * (exp (-((b^2)⁻¹-1)*(z/2)) * (2*b/(b^2)^2*(z/2)))

lemma slope_at {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun u => Rescale.weight u x) (slope b (x^2)) b := by
  have h := (((((hasDerivAt_id' b).pow 2).inv (by dsimp; positivity)).sub_const 1).neg.mul_const
    (x^2/2)).exp
  convert (hasDerivAt_inv hb.ne').mul h using 1
  · rfl
  simp only [slope,Pi.pow_apply,Pi.inv_apply,Pi.neg_apply]
  ring

lemma slope_bound (z : ℝ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ b ∈ Icc (1/2:ℝ) 2, ∀ y ∈ Icc (0:ℝ) z, ‖slope b y‖ ≤ B := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => slope p.1 p.2)
      (Icc (1/2:ℝ) 2 ×ˢ Icc (0:ℝ) z) := by
    intro p hp
    have h : p.1 ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hp.1.1).ne'
    apply ContinuousAt.continuousWithinAt
    unfold slope
    fun_prop (disch := positivity)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨max B 0,le_max_right _ _,fun b hb y hy => (hB (b,y) ⟨hb,hy⟩).trans (le_max_left _ _)⟩

end Ellipsoid
end Subthree.Regular
