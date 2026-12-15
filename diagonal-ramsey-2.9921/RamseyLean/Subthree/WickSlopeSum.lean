import Subthree.WickLogSlope

/-! The convolution recurrence for the scalar coefficients of the covariance likelihood. -/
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

lemma combined_sum (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T) (X : Vec K) (n k : ℕ) :
    combined P X T n k =
      ∑ d ∈ range (n+1), slope (centeredPower X T) (powerTrace T) (k+d) *
        normalizedQuad P X T (n-d) := by
  induction n generalizing k with
  | zero => simp [combined_zero hp hs ht,norm_quad_zero hp]
  | succ n ih =>
    rw [combined_rec hp hs ht,sum_range_succ',Nat.add_zero,Nat.sub_zero,add_comm,ih]
    congr 1
    apply sum_congr rfl
    intro d _
    rw [Nat.add_right_comm k 1 d,Nat.succ_sub_succ_eq_sub,Nat.add_assoc]

theorem quad_recurrence (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T) (X : Vec K) (n : ℕ) :
    (n+1:ℝ) * normalizedQuad P X T (n+1) =
      (-1/2) * ∑ d ∈ range (n+1), slope (centeredPower X T) (powerTrace T) d *
        normalizedQuad P X T (n-d) := by
  rw [normalized_succ hp]
  simpa only [combined,Nat.cast_zero,zero_mul,add_zero,Nat.zero_add] using
    congrArg (fun r : ℝ => (-1/2)*r) (combined_sum hp hs ht X n 0)

end Chaos

end Subthree.Frob.Residual.Retain
