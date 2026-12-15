import Subthree.WickMatrixRec

/-! Probe the open factors with positive powers of the matrix. The projection against such a power gives its trace. -/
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

def rawPower (X : Vec K) (T : Matrix K K ℝ) (k : ℕ) := ⟪X,T^(k+1)*X⟫

def powerTrace (T : Matrix K K ℝ) (k : ℕ) := (T^(k+1)).trace

def probeOne (P : Matrix K K ℝ) (X : Vec K) (T : Matrix K K ℝ) (n k : ℕ) :=
  ⟪oneOpen P X T n,T^(k+1)*X⟫

def probeTwo (P : Matrix K K ℝ) (X : Vec K) (T : Matrix K K ℝ) (n k : ℕ) :=
  ⟪twoOpen P X T n,T^(k+1)⟫

lemma probe_at_zero (hp : Pᵀ = P) (X : Vec K) (T : Matrix K K ℝ) (n : ℕ) :
    probeTwo P X T n 0 = quadWick P X T (n+1) := by
  rw [probeTwo,Nat.zero_add,pow_one,real_inner_comm,inner_entries,quad_split hp]

lemma probe_proj (hp : Pᵀ = P) (hs : P*T = T) (k : ℕ) :
    ⟪P,T^(k+1)⟫ = powerTrace T k := by
  rw [inner_trace,hp,powerTrace,pow_succ',← Matrix.mul_assoc,hs]

lemma probe_outer (ht : Tᵀ = T) (X Y : Vec K) (k : ℕ) :
    ⟪X*Yᵀ,T^(k+1)⟫ = ⟪Y,T^(k+1)*X⟫ := by
  rw [move_right,Matrix.transpose_transpose,real_inner_comm (T^(k+1)*Y),move_left,Matrix.transpose_pow,ht]

end Chaos

end Subthree.Frob.Residual.Retain
