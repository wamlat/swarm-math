import Subthree.LikelihoodLinearDerivative

/-! Hermite coefficients with the normalization in the graph expansion. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}
variable {p' : ℕ} {a : ℝ}
open Ent.Normal (turn turn_meas turn_pair turn_square)
open scoped ENNReal
open Ent.Normal (slide stretch slide_meas stretch_meas rent gain surplus fee)
open Regular.Rescale (weight weight_pos)
open Ent (Cost)
variable {σ x : ℝ}
open scoped NNReal
variable {z : ℂ} {R : ℝ} {r₀ : ℝ≥0}
variable {F G : ℂ → ℂ} {a' b' : ℂ}

lemma linear_zero_coeff (x s : ℝ) : taylor (linearExp x s) 0 = 1 := by
  simp [taylor_zero,linearExp,linearLog]

lemma linear_one_coeff (x s : ℝ) : taylor (linearExp x s) 1 = x := by
  simpa [taylor_zero,linearExp,linearLog] using linear_recursion x s 0

lemma linear_coeff (x s : ℝ) (n : ℕ) :
    taylor (linearExp x s) n = (hermite x s n / n.factorial : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hermite,linear_zero_coeff]
  | one => simp [hermite,linear_one_coeff]
  | more n h₀ h₁ =>
    have hr := linear_recursion x s (n+1)
    rw [taylor_shift (linear_analytic x s),h₁,h₀] at hr
    rw [hermite,Nat.factorial_succ (n+1),Nat.factorial_succ n]
    rw [Nat.factorial_succ n] at hr
    push_cast at hr ⊢
    have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h₁' : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h₂' : (n:ℂ)+1+1 ≠ 0 := by exact_mod_cast (n+1).succ_ne_zero
    rw [show taylor (linearExp x s) (n+1+1) = _ from
      (eq_div_iff h₂').mpr ((mul_comm _ _).trans hr)]
    field_simp

end Chaos

end Subthree.Frob.Residual.Retain
