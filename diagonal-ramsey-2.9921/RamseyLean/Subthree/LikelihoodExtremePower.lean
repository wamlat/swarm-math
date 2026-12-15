import Subthree.LikelihoodTraceGap

/-! A sufficiently high even power detects a single eigenvalue above one with a specified margin. -/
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

lemma Sample.lower_eigen (hn : X.negative < 1) (i : X.I) : -1 ≤ X.a i := by
  have h : (max 0 (-X.a i))^2 < 1 :=
    lt_of_le_of_lt (single_le_sum (f := fun i => (max 0 (-X.a i))^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)) hn
  nlinarith only [h,le_max_right (0:ℝ) (-X.a i),sq_nonneg (max 0 (-X.a i) - 1)]

lemma even_power_floor (k : ℕ) {a : ℝ} (ha : -1 ≤ a) :
    0 ≤ (a-1)*a^(2*k+2)+2*a^2 := by
  rcases le_total a 1 with h|h
  · have hab : |a| ≤ 1 := abs_le.mpr ⟨ha,h⟩
    have ht : a^(2*k+2) ≤ a^2 := by
      apply (le_abs_self _).trans
      rw [abs_pow,← sq_abs a]
      exact pow_le_pow_of_le_one (abs_nonneg _) hab (by omega)
    nlinarith only [mul_le_mul_of_nonpos_left ht (sub_nonpos.mpr h),
      mul_nonneg (by linarith : 0 ≤ a+1) (sq_nonneg a)]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h)
    (pow_nonneg (zero_le_one.trans h) _)) (by positivity)

lemma Sample.extreme_power (k : ℕ) (hn : X.negative < 1) (ht : X.traceGap k < 1)
    (hl : ‖X.matrix‖ ≤ L) (i : X.I) :
    (X.a i-1)*(X.a i)^(2*k+2) < 1+2*L^2 := by
  have hs := single_le_sum (f := fun j => (X.a j-1)*(X.a j)^(2*k+2)+2*(X.a j)^2)
    (fun j _ => even_power_floor k (X.lower_eigen hn j)) (mem_univ i)
  rw [sum_add_distrib,← mul_sum,← X.q.norm_sq] at hs
  have hh := pow_le_pow_left₀ (norm_nonneg _) hl 2
  unfold Sample.matrix at hh
  unfold Sample.traceGap at ht
  linarith only [hh,hs,ht,sq_nonneg (X.a i)]

end Chaos

end Subthree.Frob.Residual.Retain
