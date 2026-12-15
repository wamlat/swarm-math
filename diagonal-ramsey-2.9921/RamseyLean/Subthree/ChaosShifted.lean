import Subthree.ChaosSplitFiber

/-! A finite Wick polynomial on labeled slots. The marked slots take their values from the row, and the remaining slots are paired. -/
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

def piece (x : A → ℝ) (c : A → A → ℝ) (t : A → Bool) :=
  (∏ a : Fiber t true, x a.val) * paired (restricted c t false)

def shifted (x : A → ℝ) (c : A → A → ℝ) := ∑ t : A → Bool, piece x c t

lemma piece_disjoint {v : B → B → ℝ} (hc : ∀ i j, c i j = c j i)
    (hv : ∀ i j, v i j = v j i) (x : A → ℝ) (y : B → ℝ) (t : A → Bool) (u : B → Bool) :
    piece (Sum.elim x y) (disjoint c v) (Sum.elim t u) = piece x c t * piece y v u := by
  unfold piece
  rw [paired_restrict hc hv,← (splitFiber t u true).prod_comp,Fintype.prod_sum_type]
  exact mul_mul_mul_comm _ _ _ _

lemma shifted_disjoint {v : B → B → ℝ} (hc : ∀ i j, c i j = c j i)
    (hv : ∀ i j, v i j = v j i) (x : A → ℝ) (y : B → ℝ) :
    shifted (Sum.elim x y) (disjoint c v) = shifted x c * shifted y v := by
  unfold shifted
  rw [← (Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp,
    Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun u _ => piece_disjoint hc hv x y t u


end Chaos

end Subthree.Frob.Residual.Retain
