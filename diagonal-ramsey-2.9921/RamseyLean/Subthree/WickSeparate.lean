import Subthree.WickScaledEvaluation

/-! The two blocks of a Wick entry separate, since all mixed covariances vanish. -/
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
variable {p q : ℕ} {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {n : ℝ}
open Ent.Normal (pairVec)
variable {x : Vec I} {v b : Vec J} {T : Matrix I I ℝ} {S' : Vec (I × I)}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma separate (hp : Pᵀ = P) (hq : Qᵀ = Q) (x : Vec I) (v : Vec J)
    (z : Arguments I J p q) :
    evaluate (diagonalMap P Q) (pairVec x v) (coordinates z) =
      evaluate Q v z.1 * evaluate P x (doubledSlots z.2) := by
  rw [evaluate,evaluate,evaluate,← shifted_disjoint (eval_symm hq _) (eval_symm hp _)]
  congr 1
  · funext a
    rcases a with _|⟨_|_,_⟩ <;> rfl
  funext a b
  rcases a with _|⟨_|_,_⟩ <;> rcases b with _|⟨_|_,_⟩ <;>
    simp [coordinates,disjoint,diagonalMap,doubledSlots,endpoint]

lemma mixed_entry_scaled (hp : Pᵀ = P) (hq : Qᵀ = Q) (hn : 0 < n) (x : Vec I) (v : Vec J)
    (z : Arguments I J p q) :
    √(n^(p+q)) * mixedVector p q P Q n (pairVec x v) z () =
      evaluate Q (√n • v) z.1 * evaluate P (√(√n) • x) (doubledSlots z.2) := by
  rw [mixed_entry]
  change _ * evaluate _ _ _ = _
  rw [scaledCov,separate (by rw [Matrix.transpose_smul,hp]) (by rw [Matrix.transpose_smul,hq]),
    show √(n^(p+q)) = (√n)^(p+q) by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (√n)^(p+q)),pow_right_comm,Real.sq_sqrt hn.le],pow_add,mul_mul_mul_comm,eval_vector hn,eval_matrix hn]

end Chaos

end Subthree.Frob.Residual.Retain
