import Subthree.LikelihoodTaylorApproximation

/-! Leibniz's rule for the coefficients normalized by factorials. -/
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

lemma taylor_zero (F : ℂ → ℂ) : taylor F 0 = F 0 := by
  simp [taylor]

lemma taylor_congr (h : F =ᶠ[𝓝 0] G) (n : ℕ) : taylor F n = taylor G n := by
  rw [taylor,taylor,h.iteratedDeriv_eq n]

lemma taylor_product (hf : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ G 0) (n : ℕ) :
    taylor (fun z => F z * G z) n =
      ∑ i ∈ range (n+1), taylor F i * taylor G (n-i) := by
  change taylor (F*G) n = _
  rw [taylor,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (mem_range.mp hi)),taylor,taylor]
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

lemma taylor_sub (hf : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ G 0) (n : ℕ) :
    taylor (fun z => F z - G z) n = taylor F n - taylor G n := by
  change taylor (F-G) n = _
  rw [taylor,iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,sub_div,taylor,taylor]

lemma taylor_scale (hf : AnalyticAt ℂ F 0) (c : ℂ) (n : ℕ) :
    taylor (fun z => c * F z) n = c * taylor F n := by
  rw [taylor,iteratedDeriv_const_mul c hf.contDiffAt,mul_div_assoc,taylor]

lemma taylor_derivative (F : ℂ → ℂ) (n : ℕ) :
    (n+1:ℂ)*taylor F (n+1) = taylor (deriv F) n := by
  rw [taylor,taylor,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,
    ← div_div,← mul_div_assoc, mul_div_cancel₀ _ (by exact_mod_cast n.succ_ne_zero)]

end Chaos

end Subthree.Frob.Residual.Retain
