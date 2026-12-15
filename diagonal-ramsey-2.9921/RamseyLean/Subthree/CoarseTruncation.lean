import Subthree.CoarseFirst

/-! Moment transfer for a scalar action. At each stage the part exceeding two is rescaled by one half. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
namespace Sections
open Ent (action)
variable {p q : ℕ} {D H a : ℝ} {L : W → V → ℝ} {f g : V → ℝ}

def order (p : ℕ) := (2*p+2)*2

def factor (p : ℕ) := (2:ℝ)^(2*p+1)

def weight (p : ℕ) (x : ℝ) := x^2 + x^(order p)

def small (x : ℝ) := if |x| ≤ 2 then x else 0

def tail (x : ℝ) := if |x| ≤ 2 then 0 else x/2

lemma order_even (p : ℕ) : Even (order p) := ⟨2*p+2,mul_two _⟩

lemma order_two (p : ℕ) : 2 ≤ order p := by unfold order; omega

lemma factor_pos (p : ℕ) : 0 < factor p := by unfold factor; positivity

lemma order_scale (p : ℕ) : (2:ℝ)^(order p) = 4 * (factor p)^2 := by
  rw [order,pow_mul,show 2*p+2 = 2*p+1+1 by omega,pow_succ,factor]
  ring

lemma small_tail (x : ℝ) : x = small x + 2 * tail x := by
  unfold small tail
  split <;> ring

lemma weight_nn (p : ℕ) (x : ℝ) : 0 ≤ weight p x :=
  add_nonneg (sq_nonneg _) ((order_even p).pow_nonneg x)

lemma small_le (x : ℝ) : |small x| ≤ 2 := by
  unfold small
  split <;> simp_all

lemma small_sq (x : ℝ) : small x ^ 2 ≤ weight p x := by
  unfold small
  split
  · exact le_add_of_nonneg_right ((order_even p).pow_nonneg x)
  rw [zero_pow (by decide : 2 ≠ 0)]
  exact weight_nn p x

end Sections

end Subthree.Frob.Residual.Retain
