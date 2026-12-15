import Subthree.WickNormalization

/-! After normalization, increasing the probe power by one shifts down the degree with coefficient one. -/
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

omit [DecidableEq K] in
lemma norm_quad_zero (hp : Pᵀ = P) (X : Vec K) (T : Matrix K K ℝ) :
    normalizedQuad P X T 0 = 1 := by rw [normalizedQuad,quad_zero hp,wickScale_zero,mul_one]

lemma norm_one_rec (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T) (X : Vec K) (n k : ℕ) :
    normalizedOne P X T (n+1) k = rawPower X T k * normalizedQuad P X T (n+1) +
      normalizedOne P X T n (k+1) := by
  rw [normalizedOne,normalizedOne,normalizedQuad,probe_one_rec hp hs ht]
  linear_combination probeOne P X T n (k+1) * wickScale_step n

lemma norm_two_rec (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T) (X : Vec K) (n k : ℕ) :
    normalizedTwo P X T (n+1) k = normalizedOne P X T (n+1) k -
      powerTrace T k * normalizedQuad P X T (n+1) + normalizedTwo P X T n (k+1) := by
  rw [normalizedTwo,normalizedTwo,normalizedOne,normalizedQuad,probe_two_rec hp hs ht]
  linear_combination probeTwo P X T n (k+1) * wickScale_step n

end Chaos

end Subthree.Frob.Residual.Retain
