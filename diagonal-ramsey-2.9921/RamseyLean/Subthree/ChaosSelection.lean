import Subthree.ChaosPermutationWeight

/-! Reading any injective list of tensor coordinates is a contraction. -/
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
open MeasureTheory Regular
variable {P : Matrix K K ℝ} {m : Matching (A ⊕ A)}

def selector (t : A → I) : Matrix A I ℝ := Matrix.of fun a i => if t a = i then 1 else 0

omit [DecidableEq A] [Fintype A] in
lemma select_entry (t : A → I) (w : Vec I) (a : A) :
    (selector t * w) a () = w (t a) () := by
  simp [selector,Matrix.mul_apply,ite_mul]

omit [DecidableEq A] in
theorem select_op {t : A → I} (ht : Function.Injective t) : Op (selector t) 1 := by
  apply op_of_cols zero_le_one
  intro w
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [squares,squares]
  simp only [select_entry]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image t)) (fun _ _ _ => sq_nonneg _))
  rw [sum_image (fun _ _ _ _ h => ht h)]

omit [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B] in
lemma select_matrix (t : A → I) (s : B → J) (M : Matrix I J ℝ) :
    selector t * M * (selector s)ᵀ = M.submatrix t s := by
  ext i j
  simp [selector,Matrix.mul_apply,ite_mul,mul_ite]

omit [DecidableEq A] [DecidableEq B] in
lemma select_unit {t : A → I} {s : B → J} {M : Matrix I J ℝ}
    (ht : Function.Injective t) (hs : Function.Injective s) (hm : Op M 1) :
    Op (M.submatrix t s) 1 := by
  rw [← select_matrix]
  have h : Op (selector t * M) 1 := by
    rw [← one_mul (1:ℝ)]
    exact Op.trans (select_op ht) zero_le_one hm
  rw [← one_mul (1:ℝ)]
  have hy : Op (selector s)ᵀ 1 := Op.transpose (select_op hs) zero_le_one
  intro _ _ X
  exact Op.trans h zero_le_one hy X


end Chaos

end Subthree.Frob.Residual.Retain
