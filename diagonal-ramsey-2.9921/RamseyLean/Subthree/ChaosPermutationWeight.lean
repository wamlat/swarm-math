import Subthree.ChaosInternal

/-! A surviving pairing is one permuted product of covariance entries. -/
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
lemma join_pair (hp : Pᵀ = P) (t u : A → K)
    {a b : A} (h : m.val (.inl a) = .inr b) :
    oriented slotNumber (across P t u) m (.inl a) *
      oriented slotNumber (across P t u) m (.inr b) = P (t a) (u b) := by
  have g := partner_twice m (.inl a)
  rw [h] at g
  have hh := side_ne slot_inj (partner_ne m) (.inl a)
  rw [h] at hh
  rw [oriented,oriented,h,g]
  rcases hh with hh|hh
  · rw [ite_eq_left hh,ite_eq_right (not_lt.mpr hh.le),mul_one]
    rfl
  rw [ite_eq_right (not_lt.mpr hh.le),ite_eq_left hh,one_mul]
  exact across_symm hp t u (.inr b) (.inl a)

omit [DecidableEq K] [Fintype K] [DecidableEq A] in
lemma permutation_weight (hp : Pᵀ = P) (t u : A → K)
    {σ : Equiv.Perm A} (h : Joins m σ) :
    weight (across P t u) m = ∏ a, P (t a) (u (σ a)) := by
  rw [← oriented_product slotNumber slot_inj (across_symm hp t u),Fintype.prod_sum_type,
    ← Equiv.prod_comp σ (fun a => oriented slotNumber (across P t u) m (.inr a)),← prod_mul_distrib]
  exact prod_congr rfl fun a _ => join_pair hp t u (h a)


end Chaos

end Subthree.Frob.Residual.Retain
