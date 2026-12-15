import Subthree.SeriesPeriods

/-! Certified complex exponential for arbitrary encoded magnitudes
and phases, using only natural numbers in the evaluator. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

def turnExp (x y : ℕ) := (localExp x (y%period)).rotate (y/period)
def positive (x y : ℕ) := if y ≤ 2*D then localExp x y else turnExp x y
def eval (x y : ℕ) (minus : Bool) : Point :=
  if minus then (positive x y).reflect else positive x y

def cost (y : ℕ) := if y ≤ 2*D then 53000002 else 53000002+98415000000*(y/period)
def input (x y : ℕ) (minus : Bool) : ℂ := if minus then conj (arg x y) else arg x y

theorem turn_error (x y : ℕ) : ‖Complex.exp (arg x y) - (turnExp x y).v‖ ≤
    val (53000002+98415000000*(y/period)) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (Complex.exp (angle x (y%period) (y/period))) _).trans
  have he := (exp_lip (angle_cap x (y%period) (y/period)) (arg_cap x y)).trans
    (mul_le_mul_of_nonneg_left (angle_norm x y) (by norm_num))
  have hp := local_fits x (rem_bound y)
  apply (add_le_add he (le_refl _)).trans
  rw [angle_exp,turnExp,Point.v_rotate hp,← sub_mul,norm_mul,norm_pow,Complex.norm_I,
    one_pow,mul_one]
  apply (add_le_add le_rfl (local_bound x (rem_bound y))).trans_eq
  rw [val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  ring

lemma positive_error (x y : ℕ) :
    ‖Complex.exp (arg x y) - (positive x y).v‖ ≤ val (cost y) := by
  rw [positive,cost]
  split
  · rename_i hy
    rw [val,Nat.cast_ofNat]
    exact local_bound x hy
  exact turn_error x y

lemma positive_fits (x y : ℕ) : (positive x y).Fits := by
  rw [positive]
  split
  · exact local_fits x ‹_›
  exact (local_fits x (rem_bound y)).rotate _

theorem eval_fits (x y : ℕ) (minus : Bool) : (eval x y minus).Fits := by
  cases minus
  · exact positive_fits x y
  exact (positive_fits x y).reflect

theorem eval_error (x y : ℕ) (minus : Bool) :
    ‖Complex.exp (input x y minus) - (eval x y minus).v‖ ≤ val (cost y) := by
  rw [input,eval]
  split
  · rw [Complex.exp_conj,Point.v_reflect (positive_fits x y),← map_sub,RCLike.norm_conj]
    exact positive_error x y
  exact positive_error x y

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
