import Subthree.SpherePart
import Subthree.AngularPowers

/-! The distribution of one coordinate's share in a block of
k+2 standard normal squares. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Rescale
open _root_.Subthree.Regular.Frame
variable {ι : Type} [Fintype ι]


def moment (s : ℝ) (j : ℕ) := Gamma (s+j) / Gamma s

lemma moment_pos {s : ℝ} (hs : 0 < s) (j : ℕ) : 0 < moment s j :=
  div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos hs)

lemma step {s : ℝ} (hs : 0 < s) (j : ℕ) :
    moment s (j+1) = (j+s)*moment s j := by
  rw [moment,Nat.cast_add,Nat.cast_one,← add_assoc,Gamma_add_one (by positivity),moment]
  ring

lemma split_moment {k : ℕ} (i : ι) (hc : Fintype.card ι = k+2) (j : ℕ) :
    (∫ x, ratio i x ^ j ∂stdLaw ι) * moment (((k:ℝ)+2)/2) j = moment (1/2) j := by
  have hi : 0 < Fintype.card ι := by omega
  have he : (∫ x, (energy x)^j ∂stdLaw ι) = moment (((k:ℝ)+2)/2) j := by
    rw [← integral_map energy_meas.aemeasurable (f := fun x => x^j) (by fun_prop),
      energy_law hi,hc,GammaLaw.moment (by positivity)]
    push_cast
    rfl
  have ha : (∫ x, (energyAt i x)^j ∂stdLaw ι) = moment (1/2) j := by
    rw [← integral_map (at_meas i).aemeasurable (f := fun x => x^j) (by fun_prop),
      at_law,GammaLaw.moment (by norm_num)]
    rfl
  have h : IndepFun (fun x => ratio i x ^ j) (fun x => energy x ^ j) (stdLaw ι) :=
    (free_coord i).comp (measurable_id'.pow_const j) (measurable_id'.pow_const j)
  rw [← he,← ha,← h.integral_fun_mul_eq_mul_integral
    ((ratio_meas i).pow_const j).aestronglyMeasurable
    (energy_meas.pow_const j).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [at_pos] with x hx
  have hp := (hx i).trans_le (energy_bound i x)
  rw [← mul_pow,ratio,div_mul_cancel₀ _ hp.ne']

lemma matched {k : ℕ} (i : ι) (hc : Fintype.card ι = k+2) (j : ℕ) :
    (∫ x, ratio i x ^ j ∂stdLaw ι) = ∫ b, b^j ∂Tilt.Angular.law k := by
  let s := ((k:ℝ)+2)/2
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < (1/2 : ℝ) := by norm_num
  have h (l : ℕ) :
      (∫ b, b^l ∂Tilt.Angular.law k) * moment s l = moment (1/2) l := by
    induction l with
    | zero =>
      simp only [moment,pow_zero,Nat.cast_zero,add_zero,div_self (Gamma_pos_of_pos ht).ne',
        div_self (Gamma_pos_of_pos hs).ne',integral_const,probReal_univ,one_smul,mul_one]
    | succ l ih =>
      rw [step hs,step ht]
      have he := Tilt.Angular.power_recurrence k l
      change (l+s)*(∫ b, b^(l+1) ∂Tilt.Angular.law k) = _ at he
      rw [mul_left_comm,← mul_assoc,he,mul_assoc,ih]
  exact mul_right_cancel₀ (moment_pos hs j).ne' ((split_moment i hc j).trans (h j).symm)

theorem fraction_law {k : ℕ} (i : ι) (hc : Fintype.card ι = k+2) :
    (stdLaw ι).map (ratio i) = Tilt.Angular.law k := by
  have : IsProbabilityMeasure ((stdLaw ι).map (ratio i)) :=
    (Measure.isProbabilityMeasure_map_iff (ratio_meas i).aemeasurable).mpr inferInstance
  apply Laplace.cube
  · apply (ae_map_iff (ratio_meas i).aemeasurable
      (p := fun b => b ∈ Icc (0:ℝ) 1) measurableSet_Icc).mpr
    exact ae_of_all _ (ratio_bound i)
  · exact (Tilt.Angular.supported k).mono fun _ h => Ioo_subset_Icc_self h
  intro j
  rw [integral_map (ratio_meas i).aemeasurable (by fun_prop)]
  exact matched i hc j

end Rescale
end Subthree.Regular
