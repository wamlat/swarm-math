import Subthree.LikelihoodEvenScore

/-! The support test for an even power bounds the excess of the next odd trace over that even trace. -/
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

def evenGain (k : ℕ) : ℝ → (ℕ → ℝ) → ℝ := fun _ τ => τ (2*k+1+1)

def Sample.traceGap (k : ℕ) := ∑ i, (X.a i - 1) * (X.a i)^(2*k+2)

lemma Sample.traceGap_le (k : ℕ) (d : ℝ) :
    X.traceGap k ≤ X.gap d (evenTest k) (evenGain k) := by
  have he : gaussianMean (fun s τ u => max 0 (evenTest k s τ u)) X.v X.matrix = 0 := by
    have hz : standardTest (fun s τ u => max 0 (evenTest k s τ u)) X.v X.matrix =
        fun _ => 0 := funext fun w => max_eq_left (X.even_nonpos w k)
    rw [gaussianMean,hz,integral_zero]
  rw [gap,supportGap,X.even_mean,he,mul_zero,sub_zero]
  apply le_max_of_le_right
  rw [evenGain,powerTrace,powerTrace,pow_succ' X.matrix (2*k+1+1),matrix,← X.q.poly_power,
    ← X.q.mul,X.q.trace,X.q.trace,← sub_eq_add_neg,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by rw [sub_mul,one_mul])

end Chaos

end Subthree.Frob.Residual.Retain
