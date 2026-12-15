import Subthree.LikelihoodCovarianceSeries

/-! The Gaussian shift factor satisfies a two-term differential equation. -/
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

def linearExp (x s : ℝ) (z : ℂ) := Complex.exp (linearLog x s z)

lemma linear_analytic (x s : ℝ) : AnalyticAt ℂ (linearExp x s) 0 := by
  have h : DifferentiableOn ℂ (linearLog x s) Set.univ := by unfold linearLog; fun_prop
  exact (h.analyticAt univ_mem).cexp

lemma linearExp_derivative (x s : ℝ) :
    deriv (linearExp x s) =ᶠ[𝓝 (0:ℂ)] fun z =>
      x * linearExp x s z - s * (z * linearExp x s z) := by
  filter_upwards with z
  have h := ((hasDerivAt_id' z).mul_const (x:ℂ)).sub
    ((((hasDerivAt_id' z).pow 2).mul_const (s:ℂ)).div_const (2:ℂ))
  unfold linearExp linearLog
  refine h.cexp.deriv.trans ?_
  simp only [Pi.sub_apply,Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

lemma linear_recursion (x s : ℝ) (n : ℕ) :
    (n+1:ℂ)*taylor (linearExp x s) (n+1) = x*taylor (linearExp x s) n -
      s*taylor (fun z => z*linearExp x s z) n := by
  have ha := linear_analytic x s
  have hb : AnalyticAt ℂ (fun z => z*linearExp x s z) 0 := analyticAt_id.mul ha
  have hc : AnalyticAt ℂ (fun z => (x:ℂ)*linearExp x s z) 0 := analyticAt_const.mul ha
  have hd : AnalyticAt ℂ (fun z => (s:ℂ)*(z*linearExp x s z)) 0 := analyticAt_const.mul hb
  rw [taylor_derivative,taylor_congr (linearExp_derivative x s),
    taylor_sub hc hd,taylor_scale ha,taylor_scale hb]

end Chaos

end Subthree.Frob.Residual.Retain
