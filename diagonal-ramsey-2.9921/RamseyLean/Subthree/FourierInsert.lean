import Subthree.FourierLimit
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Inserting one cumulant into the frequency integral. The quadratic
growth cancels against the denominator before integration. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel


def insertH (p : Form) (δ : ℝ) (a b : Action) (c u : ℝ) :=
  weight u * (transform p δ a b u * H (line p.s u) c).re

def fee (p : Form) (δ : ℝ) (a b : Action) (c : ℝ) :=
  (2*π)⁻¹ * ∫ u, insertH p δ a b c u

def envelope (p : Form) (r q : Range) (δ u : ℝ) :=
  (4/(1-base p.s) * exp (ceiling p r q)) * exp (-δ*u^2)

variable {r q : Range} {a b : Action} (p : Form) {δ s c : ℝ}

lemma weight_line (hs : s ∈ Ico (0:ℝ) 1) (u : ℝ) : weight u * ‖line s u‖^2 ≤ 4 := by
  have hb := base_range hs
  have he : ‖line s u‖^2 ≤ 1+(2*u)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,line_re,line_im]
    have h₁ := pow_le_pow_left₀ hb.1 hb.2.le 2
    have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr hs.2.le)
      (by linarith only [hs.1] : 1-s ≤ 2) 2
    rw [mul_pow]
    nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg u)]
  exact (mul_le_mul_of_nonneg_left he (weight_pos _).le).trans_eq (by
    rw [weight,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one])

lemma weight_H (hs : s ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) (u : ℝ) :
    weight u * ‖H (line s u) c‖ ≤ 4/(1-base s) := by
  apply le_trans (mul_le_mul_of_nonneg_left (H_norm (strip hs u) hc) (weight_pos _).le)
  rw [line_re,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (weight_line hs u) (sub_nonneg.mpr (base_range hs).2.le)

lemma int_envelope (hd : 0 < δ) (r q : Range) : Integrable (envelope p r q δ) :=
  (integrable_exp_neg_mul_sq hd).const_mul _

lemma insert_bound (hr : r.C ≤ 1) (hq : q.C ≤ 1) (ha : Controlled r a)
    (hb : Controlled q b) (hc : c ∈ Icc (0:ℝ) 1) (u : ℝ) :
    ‖insertH p δ a b c u‖ ≤ envelope p r q δ u := by
  rw [insertH,norm_mul,Real.norm_of_nonneg (weight_pos _).le,Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (weight_pos _).le)
  rw [norm_mul,mul_comm ‖transform _ _ _ _ _‖,← mul_assoc]
  apply le_trans (mul_le_mul (weight_H p.hs hc u) (transform_bound p hr hq ha hb u)
    (norm_nonneg _) (div_nonneg (by norm_num) (sub_nonneg.mpr (base_range p.hs).2.le)))
  rw [envelope,sub_eq_add_neg (ceiling p r q),exp_add,neg_mul,mul_assoc]

lemma insert_cont (hr : r.C ≤ 1) (hq : q.C ≤ 1) (ha : Controlled r a)
    (hb : Controlled q b) (hc : c ∈ Icc (0:ℝ) 1) : Continuous (insertH p δ a b c) :=
  weight_cont.mul (Complex.continuous_re.comp ((transform_cont p hr hq ha hb).mul (cont_freq p.hs hc)))

lemma insert_int (hr : r.C ≤ 1) (hq : q.C ≤ 1) (ha : Controlled r a)
    (hb : Controlled q b) (hc : c ∈ Icc (0:ℝ) 1) (hd : 0 < δ) :
    Integrable (insertH p δ a b c) :=
  (int_envelope p hd r q).mono' (insert_cont p hr hq ha hb hc).aestronglyMeasurable
    (Eventually.of_forall (insert_bound p hr hq ha hb hc))

lemma fee_cont (hr : r.C ≤ 1) (hq : q.C ≤ 1) (ha : Controlled r a)
    (hb : Controlled q b) (hd : 0 < δ) : ContinuousOn (fee p δ a b) (Icc 0 r.C) := by
  apply ContinuousOn.mul continuousOn_const
  apply continuousOn_of_dominated (bound := envelope p r q δ)
  · exact fun _ hc => (insert_cont p hr hq ha hb (limit_range hr hc)).aestronglyMeasurable
  · exact fun _ hc => Eventually.of_forall (insert_bound p hr hq ha hb (limit_range hr hc))
  · exact int_envelope p hd r q
  exact Eventually.of_forall fun u => continuousOn_const.mul
    (Complex.continuous_re.comp_continuousOn (continuousOn_const.mul
      ((cont_scale p.hs u).mono (limit_range hr))))

end Kernel

end Subthree.Marginal.Extreme
