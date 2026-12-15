import Subthree.WickSlopeSum

/-! Define scalar coefficients by their logarithmic derivative and identify them with the normalized Wick contractions. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Wick
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B D K I J S T : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K]
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {c d : A → A → ℝ}
variable {p q n : ℕ} {P : Matrix K K ℝ} {X b : Vec K} {T : Matrix K K ℝ}

def covarianceCoeff (u τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ((-1/2) * ∑ d ∈ range (n+1), slope u τ d * covarianceCoeff u τ (n-d)) / (n+1:ℝ)
termination_by n => n
decreasing_by omega

lemma covariance_unique {u τ a : ℕ → ℝ} (ha : a 0 = 1)
    (hr : ∀ n : ℕ, (n+1:ℝ) * a (n+1) =
      (-1/2) * ∑ d ∈ range (n+1), slope u τ d * a (n-d)) :
    ∀ n, a n = covarianceCoeff u τ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [covarianceCoeff,ha]
    | succ n =>
      rw [covarianceCoeff,eq_div_iff (by positivity),mul_comm,hr]
      congr 1
      apply sum_congr rfl
      intro d _
      rw [ih (n-d) (by omega)]

theorem quad_scalar (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T) (X : Vec K) (n : ℕ) :
    normalizedQuad P X T n = covarianceCoeff (centeredPower X T) (powerTrace T) n :=
  covariance_unique (norm_quad_zero hp _ _) (quad_recurrence hp hs ht X) n

end Chaos

end Subthree.Frob.Residual.Retain
