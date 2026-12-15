import Subthree.ChaosCrossPermutation

/-! An internal pair contributes zero after the covariance cancellation. -/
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

omit [DecidableEq K] [Fintype K] [DecidableEq A] in
lemma internal_zero (hp : Pᵀ = P) (t u : A → K)
    {a b : A} (h : m.val (.inl a) = .inl b) :
    weight (across P t u) m = 0 := by
  have g := partner_twice m (.inl a)
  rw [h] at g
  rw [← oriented_product slotNumber slot_inj (across_symm hp t u)]
  have hh := side_ne slot_inj (partner_ne m) (.inl a)
  rw [h] at hh
  rcases hh with hh|hh
  · apply prod_eq_zero (mem_univ (.inl a))
    rw [oriented,h,ite_eq_left hh]
    rfl
  apply prod_eq_zero (mem_univ (.inl b))
  rw [oriented,g,ite_eq_left hh]
  rfl


end Chaos

end Subthree.Frob.Residual.Retain
