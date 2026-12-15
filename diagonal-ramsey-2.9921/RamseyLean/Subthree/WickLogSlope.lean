import Subthree.WickNormalizedRec

/-! Combine the two open contractions to isolate the coefficient of the logarithmic derivative. -/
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

def centeredPower (X : Vec K) (T : Matrix K K ℝ) (k : ℕ) :=
  rawPower X T k - powerTrace T k

def slope (u τ : ℕ → ℝ) (k : ℕ) := (k+1:ℝ)*u k + k*τ k

def combined (P : Matrix K K ℝ) (X : Vec K) (T : Matrix K K ℝ) (n k : ℕ) :=
  normalizedTwo P X T n k + k*normalizedOne P X T n k

lemma combined_zero (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T) (X : Vec K) (k : ℕ) :
    combined P X T 0 k = slope (centeredPower X T) (powerTrace T) k := by
  rw [combined,normalizedOne,normalizedTwo,probe_one_zero hp,probe_two_zero hp hs ht,
    wickScale_zero,slope,centeredPower]
  ring

lemma combined_rec (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T) (X : Vec K) (n k : ℕ) :
    combined P X T (n+1) k =
      slope (centeredPower X T) (powerTrace T) k * normalizedQuad P X T (n+1) +
        combined P X T n (k+1) := by
  rw [combined,combined,norm_two_rec hp hs ht,norm_one_rec hp hs ht,slope,centeredPower,
    Nat.cast_add,Nat.cast_one]
  ring

end Chaos

end Subthree.Frob.Residual.Retain
