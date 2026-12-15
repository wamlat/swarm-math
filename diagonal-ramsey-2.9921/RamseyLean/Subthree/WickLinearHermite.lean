import Subthree.WickLinearStep

/-! Identify every vector contraction with the scalar Hermite polynomial at the measured coordinate and variance. -/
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

def hermite (x s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => x*hermite x s (n+1) - (n+1:ℝ)*s*hermite x s n

omit [DecidableEq K] in
lemma linear_one (hp : Pᵀ = P) (X b : Vec K) : linearWick P X b 1 = ⟪X,b⟫ := by
  rw [linear_split hp X b 0,real_inner_comm,entries]
  simp only [open_zero hp]

omit [DecidableEq K] in
lemma linear_rec (hp : Pᵀ = P) (hb : P*b = b) (X : Vec K) (n : ℕ) :
    linearWick P X b (n+2) =
      ⟪X,b⟫ * linearWick P X b (n+1) - (n+1:ℝ) * ‖b‖^2 * linearWick P X b n := by
  rw [linear_split hp X b (n+1),real_inner_comm b X,entries,squares]
  simp only [open_step hp,hb,sum_mul,mul_sum,mul_sub]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

omit [DecidableEq K] in
theorem linear_hermite (hp : Pᵀ = P) (hb : P*b = b) (X : Vec K) (n : ℕ) :
    linearWick P X b n = hermite ⟪X,b⟫ (‖b‖^2) n := by
  induction n using Nat.twoStepInduction with
  | zero => exact linear_zero hp _ _
  | one => exact linear_one hp _ _
  | more n h₀ h₁ => rw [linear_rec hp hb X n,h₀,h₁,hermite]

end Chaos

end Subthree.Frob.Residual.Retain
