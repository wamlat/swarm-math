import Subthree.WickPowerProbes

/-! Scalar recurrences for a vector probe and a matrix probe of every positive order. -/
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

lemma probe_one_zero (hp : Pᵀ = P) (X : Vec K) (T : Matrix K K ℝ) (k : ℕ) :
    probeOne P X T 0 k = rawPower X T k := by rw [probeOne,one_zero hp,rawPower]

lemma probe_two_zero (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T) (X : Vec K) (k : ℕ) :
    probeTwo P X T 0 k = rawPower X T k - powerTrace T k := by
  rw [probeTwo,two_zero hp,inner_sub_left,probe_proj hp hs,probe_outer ht,rawPower]

lemma probe_one_rec (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T)
    (X : Vec K) (n k : ℕ) :
    probeOne P X T (n+1) k =
      quadWick P X T (n+1) * rawPower X T k - 2*(n+1:ℝ) * probeOne P X T n (k+1) := by
  rw [probeOne,one_rec hp hs ht,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    move_left,ht,← Matrix.mul_assoc,← pow_succ']
  rfl

lemma probe_two_rec (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T)
    (X : Vec K) (n k : ℕ) :
    probeTwo P X T (n+1) k =
      probeOne P X T (n+1) k - quadWick P X T (n+1) * powerTrace T k -
        2*(n+1:ℝ) * probeTwo P X T n (k+1) := by
  rw [probeTwo,two_rec hp hs ht,inner_sub_left,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,probe_outer ht,probe_proj hp hs,move_left,ht,← pow_succ']
  rfl

end Chaos

end Subthree.Frob.Residual.Retain
