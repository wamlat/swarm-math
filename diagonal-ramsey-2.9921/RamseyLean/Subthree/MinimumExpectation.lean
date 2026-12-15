import Subthree.MinimumKernel

/-! Integrate the pointwise identity using independence. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open ProbabilityTheory
variable {ν η : Measure ℝ} (p : Form) (d : Spectrum ν) (e : Spectrum η)

lemma center_int (hd : ∀ n, d.c n ≤ 1) (he : ∀ n, e.c n ≤ 1) :
    Integrable (fun x => exp (center p x)) (ν.prod η) := by
  have ha := integrable_real d hd
    (t := base p.s) ⟨half_pos (add_pos_of_pos_of_nonneg zero_lt_one p.hs.1),(base_range p.hs).2⟩
  have hb := integrable_real e he
    (t := base p.t) ⟨half_pos (add_pos_of_pos_of_nonneg zero_lt_one p.ht.1),(base_range p.ht).2⟩
  simp only [center,exp_add]
  exact (ha.mul_prod hb).mul_const _

lemma payoff_int (hd : ∀ n, d.c n ≤ 1) (he : ∀ n, e.c n ≤ 1) :
    Integrable (payoff p) (ν.prod η) := by
  apply (center_int p d e hd he).mono' (by unfold payoff; fun_prop)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (payoff_nn p x),payoff_eq]
  exact mul_le_of_le_one_right (exp_pos _).le
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by norm_num)))

lemma joint_int (hd : ∀ n, d.c n ≤ 1) (he : ∀ n, e.c n ≤ 1) :
    Integrable (Function.uncurry (joint p)) ((ν.prod η).prod volume) :=
  ((center_int p d e hd he).mul_prod weight_int).mono'
    (joint_cont p).aestronglyMeasurable (Eventually.of_forall fun x => (joint_norm p x.1 x.2).le)

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure η]

lemma joint_mean (hd : ∀ n, d.c n ≤ 1) (he : ∀ n, e.c n ≤ 1) (u : ℝ) :
    (∫ x, joint p x u ∂ν.prod η) = (weight u:ℂ)*transform p 0 (spectral d) (spectral e) u := by
  simp_rw [joint_eq]
  rw [integral_const_mul,integral_mul_const,
    integral_prod_mul (fun x : ℝ => Complex.exp (line p.s u * x))
      (fun y : ℝ => Complex.exp (line p.t (-u) * y))]
  change _ * (complexMGF id ν (line p.s u) * complexMGF id η (line p.t (-u)) * _) = _
  rw [mgf_line d p.hs hd,mgf_line e p.ht he,← Complex.exp_add,← Complex.exp_add,transform]

theorem expectation (hd : ∀ n, d.c n ≤ 1) (he : ∀ n, e.c n ≤ 1) :
    objective p 0 (spectral d) (spectral e) = ∫ x, payoff p x ∂ν.prod η := by
  have hi := joint_int p d e hd he
  have hr : Integrable (fun u => ∫ x, joint p x u ∂ν.prod η) := hi.integral_prod_right
  have hx := integral_integral_swap (f := joint p) hi
  simp_rw [pointwise] at hx
  rw [integral_complex_ofReal,integral_const_mul] at hx
  have hv : (∫ u, (∫ x, joint p x u ∂ν.prod η).re) =
      (∫ u, ∫ x, joint p x u ∂ν.prod η).re := integral_re hr
  rw [← hx,Complex.ofReal_re] at hv
  simp_rw [joint_mean p d e hd he,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at hv
  rw [objective]
  unfold integrand
  rw [hv,inv_mul_cancel_left₀ (by positivity : 2*π ≠ 0)]

theorem expectation_nn (hd : ∀ n, d.c n ≤ 1) (he : ∀ n, e.c n ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (payoff p x) ∂ν.prod η) =
      ENNReal.ofReal (objective p 0 (spectral d) (spectral e)) := by
  rw [expectation p d e hd he,ofReal_integral_eq_lintegral_ofReal (payoff_int p d e hd he)
    (Eventually.of_forall (payoff_nn p))]

end Kernel

end Subthree.Marginal.Extreme
