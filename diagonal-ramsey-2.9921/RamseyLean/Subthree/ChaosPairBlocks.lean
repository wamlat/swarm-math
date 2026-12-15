import Subthree.ChaosPairRestriction

/-! Deleting cross-block covariances factors the scalar Gaussian moment exactly. -/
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

def blocked (t : A → I) (c : A → A → ℝ) (a b : A) :=
  if t a = t b then c a b else 0

omit [Fintype I] [DecidableEq A] in
lemma weight_blocked (t : A → I) (c : A → A → ℝ) (m : Matching A) :
    weight (blocked t c) m = if Compatible t m then weight c m else 0 := by
  unfold weight blocked
  split
  · next h =>
    exact prod_congr rfl fun i _ => ite_eq_left ((compatible_iff t m).mp h i)
  next h =>
    rw [compatible_iff] at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem paired_blocks (t : A → I) (hc : ∀ i j, c i j = c j i) :
    paired (blocked t c) =
      ∏ i, paired (fun a b : Fiber t i => c a.val b.val) := by
  have he : paired (blocked t c) = ∑ m : Within t, weight c m.val := by
    simp only [paired,weight_blocked,← sum_filter]
    rw [← sum_subtype_eq_sum_filter]
    simp
  rw [he]
  unfold paired
  rw [Fintype.prod_sum,← (fibersEquiv t).sum_comp]
  exact sum_congr rfl fun m _ => partition_weight t hc m


end Chaos

end Subthree.Frob.Residual.Retain
