import Subthree.LikelihoodTaylorShift

/-! Taylor coefficients of a reciprocal linear factor and its square. -/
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

def resolvent (a z : ℂ) := (1-z*a)⁻¹

lemma resolvent_analytic (a : ℂ) : AnalyticAt ℂ (resolvent a) 0 := by
  have hh : AnalyticAt ℂ (fun z => 1-z*a) 0 :=
    analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  exact hh.inv (by simp)

lemma resolvent_coeff (a : ℂ) (n : ℕ) : taylor (resolvent a) n = a^n := by
  induction n with
  | zero => simp [taylor_zero,resolvent]
  | succ n ih =>
    have he : (fun z => resolvent a z - a*(z*resolvent a z)) =ᶠ[𝓝 (0:ℂ)] fun _ => 1 := by
      have hh : ContinuousAt (fun z : ℂ => 1-z*a) 0 := by fun_prop
      filter_upwards [hh.eventually_ne (by simp : 1-(0:ℂ)*a ≠ 0)] with z hz
      change 1-z*a ≠ 0 at hz
      unfold resolvent
      field_simp
    have ha := resolvent_analytic a
    have hz : AnalyticAt ℂ (fun z => z*resolvent a z) 0 := analyticAt_id.mul ha
    have hc : AnalyticAt ℂ (fun z => a*(z*resolvent a z)) 0 := analyticAt_const.mul hz
    have hh := taylor_congr he (n+1)
    rw [taylor_sub ha hc,taylor_scale hz,taylor_shift ha,ih] at hh
    have h₁ : taylor (fun _ => 1) (n+1) = 0 := by simp [taylor,iteratedDeriv_const]
    rw [h₁] at hh
    rw [pow_succ']
    exact sub_eq_zero.mp hh

lemma resolvent_square (a : ℂ) (n : ℕ) :
    taylor (fun z => resolvent a z * resolvent a z) n = (n+1:ℂ)*a^n := by
  rw [taylor_product (resolvent_analytic _) (resolvent_analytic _)]
  have hh (i : ℕ) (hi : i ∈ range (n+1)) :
      taylor (resolvent a) i * taylor (resolvent a) (n-i) = a^n := by
    rw [resolvent_coeff,resolvent_coeff,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [sum_congr rfl hh,sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]

end Chaos

end Subthree.Frob.Residual.Retain
