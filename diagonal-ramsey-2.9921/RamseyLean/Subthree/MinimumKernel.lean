import Subthree.CauchyInverse
import Subthree.ComplexSpectrum

/-! Express the minimum as its geometric mean times a function
of the difference of the two exponents. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel


def center (p : Form) (x : ℝ × ℝ) := base p.s*x.1 + base p.t*x.2 + p.offset
def delta (p : Form) (x : ℝ × ℝ) := (1-p.s)*x.1 - (1-p.t)*x.2 - p.z

def payoff (p : Form) (x : ℝ × ℝ) :=
  min (exp (x.1 + p.t*x.2 - p.z/2 + p.offset))
      (exp (p.s*x.1 + x.2 + p.z/2 + p.offset))

def joint (p : Form) (x : ℝ × ℝ) (u : ℝ) :=
  (exp (center p x):ℂ)*((weight u:ℂ)*Complex.exp (((u*delta p x:ℝ):ℂ)*Complex.I))

variable (p : Form)

lemma payoff_eq (x : ℝ × ℝ) : payoff p x = exp (center p x) * exp (-|delta p x|/2) := by
  rw [payoff,← exp_add]
  rcases le_total 0 (delta p x) with h|h
  · rw [abs_of_nonneg h,min_eq_right (exp_le_exp.mpr (by unfold delta at h; linarith only [h]))]
    unfold center delta base
    congr 1
    ring
  rw [abs_of_nonpos h,min_eq_left (exp_le_exp.mpr (by unfold delta at h; linarith only [h]))]
  unfold center delta base
  congr 1
  ring

lemma payoff_nn (x : ℝ × ℝ) : 0 ≤ payoff p x := by
  rw [payoff_eq]; positivity

lemma pointwise (x : ℝ × ℝ) : (∫ u, joint p x u) = ((2*π*payoff p x:ℝ):ℂ) := by
  unfold joint
  rw [integral_const_mul,cauchy,payoff_eq]
  push_cast
  ring

lemma joint_norm (x : ℝ × ℝ) (u : ℝ) : ‖joint p x u‖ = exp (center p x) * weight u := by
  rw [joint,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (weight_pos _).le]

lemma joint_eq (x : ℝ × ℝ) (u : ℝ) :
    joint p x u = (weight u:ℂ) * (Complex.exp (line p.s u * x.1) *
      Complex.exp (line p.t (-u) * x.2) * Complex.exp (phase p 0 u)) := by
  rw [joint,Complex.ofReal_exp,mul_left_comm,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  unfold center delta line phase
  push_cast
  ring_nf

lemma joint_cont : Continuous (Function.uncurry (joint p)) := by
  unfold Function.uncurry joint weight center delta
  have hn : ∀ x : (ℝ × ℝ) × ℝ, 1 + (2*x.2)^2 ≠ 0 := fun _ => by positivity
  fun_prop (disch := exact hn _)

end Kernel

end Subthree.Marginal.Extreme
