import Subthree.CumulantAction

/-! The frequency integral for the symmetric minimum, with a real
shift for the one-variable normalization. A nonnegative damping
coefficient gives the smoothed and limiting objectives. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel


structure Form where
  s : ℝ
  t : ℝ
  z : ℝ
  offset : ℝ
  hs : s ∈ Ico (0:ℝ) 1
  ht : t ∈ Ico (0:ℝ) 1

def weight (u : ℝ) := 4 * (1 + (2*u)^2)⁻¹
def phase (p : Form) (δ u : ℝ) : ℂ :=
  ((p.offset - δ*u^2:ℝ):ℂ) - ((p.z*u:ℝ):ℂ)*Complex.I

def transform (p : Form) (δ : ℝ) (a b : Action) (u : ℝ) :=
  Complex.exp (K a p.s u + K b p.t (-u) + phase p δ u)

def integrand (p : Form) (δ : ℝ) (a b : Action) (u : ℝ) :=
  weight u * (transform p δ a b u).re

def objective (p : Form) (δ : ℝ) : Objective := fun a b =>
  (2*π)⁻¹ * ∫ u, integrand p δ a b u

def damping (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def ceiling (p : Form) (r q : Range) := r.W*B p.s + q.W*B p.t + p.offset

lemma damping_pos (n : ℕ) : 0 < damping n := by unfold damping; positivity
lemma vanishes : Tendsto damping atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma weight_pos (u : ℝ) : 0 < weight u := by unfold weight; positivity
lemma weight_cont : Continuous weight := by
  unfold weight
  exact continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun _ => by positivity))

lemma weight_int : Integrable weight :=
  (integrable_inv_one_add_mul_sq (by norm_num : (2:ℝ) ≠ 0)).const_mul 4

lemma weight_eq (u : ℝ) : weight u = (1/4+u^2)⁻¹ := by
  rw [weight,show 1 + (2*u)^2 = 4*(1/4+u^2) by ring,mul_inv,← mul_assoc,
    mul_inv_cancel₀ (by norm_num : (4:ℝ) ≠ 0),one_mul]

variable {r q : Range} {a b : Action} (p : Form) {δ : ℝ}

lemma phase_re (u : ℝ) : (phase p δ u).re = p.offset - δ*u^2 := by
  rw [phase,Complex.sub_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,sub_zero]

lemma transform_bound (hr : r.C ≤ 1) (hq : q.C ≤ 1) (ha : Controlled r a)
    (hb : Controlled q b) (u : ℝ) :
    ‖transform p δ a b u‖ ≤ exp (ceiling p r q - δ*u^2) := by
  rw [transform,Complex.norm_exp,Complex.add_re,Complex.add_re,phase_re,ceiling,exp_le_exp]
  linarith only [K_cap p.hs hr ha u,K_cap p.ht hq hb (-u)]

lemma bound (hr : r.C ≤ 1) (hq : q.C ≤ 1) (ha : Controlled r a)
    (hb : Controlled q b) (hd : 0 ≤ δ) (u : ℝ) :
    ‖integrand p δ a b u‖ ≤ weight u * exp (ceiling p r q) := by
  rw [integrand,norm_mul,Real.norm_of_nonneg (weight_pos u).le,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((transform_bound p hr hq ha hb u).trans (exp_le_exp.mpr
      (sub_le_self _ (mul_nonneg hd (sq_nonneg _)))))) (weight_pos _).le

lemma transform_cont (hr : r.C ≤ 1) (hq : q.C ≤ 1) (ha : Controlled r a)
    (hb : Controlled q b) : Continuous (transform p δ a b) := by
  have h := (K_freq p.hs hr ha).add ((K_freq p.ht hq hb).comp continuous_neg)
  exact (h.add (by unfold phase; fun_prop : Continuous (phase p δ))).cexp

lemma cont (hr : r.C ≤ 1) (hq : q.C ≤ 1) (ha : Controlled r a)
    (hb : Controlled q b) : Continuous (integrand p δ a b) :=
  weight_cont.mul (Complex.continuous_re.comp (transform_cont p hr hq ha hb))

end Kernel

end Subthree.Marginal.Extreme
