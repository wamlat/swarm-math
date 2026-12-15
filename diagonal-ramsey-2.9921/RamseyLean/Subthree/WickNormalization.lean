import Subthree.WickProbeRec

/-! Factorial normalization for the matrix coefficients of the likelihood. -/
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

def wickScale (n : ℕ) : ℝ := (-1/2)^n / n.factorial

lemma wickScale_zero : wickScale 0 = 1 := by norm_num [wickScale]

lemma wickScale_succ (n : ℕ) : (n+1:ℝ) * wickScale (n+1) = (-1/2) * wickScale n := by
  simp only [wickScale,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hn : (0:ℝ) < n.factorial := by positivity
  field_simp

lemma wickScale_step (n : ℕ) : -(wickScale (n+1) * (2*(n+1:ℝ))) = wickScale n := by
  linarith only [wickScale_succ n]

def normalizedQuad (P : Matrix K K ℝ) (X : Vec K) (T : Matrix K K ℝ) (n : ℕ) :=
  wickScale n * quadWick P X T n

def normalizedOne (P : Matrix K K ℝ) (X : Vec K) (T : Matrix K K ℝ) (n k : ℕ) :=
  wickScale n * probeOne P X T n k

def normalizedTwo (P : Matrix K K ℝ) (X : Vec K) (T : Matrix K K ℝ) (n k : ℕ) :=
  wickScale n * probeTwo P X T n k

lemma normalized_succ (hp : Pᵀ = P) (X : Vec K) (T : Matrix K K ℝ) (n : ℕ) :
    (n+1:ℝ) * normalizedQuad P X T (n+1) = (-1/2) * normalizedTwo P X T n 0 := by
  rw [normalizedQuad,normalizedTwo,probe_at_zero hp,← mul_assoc,wickScale_succ,mul_assoc]

end Chaos

end Subthree.Frob.Residual.Retain
