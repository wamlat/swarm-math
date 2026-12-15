import Subthree.HeavyWords

/-! Subadditivity of the squared mass under finite covers. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

omit [Fintype L] in
lemma massOf_mono {S T : Finset (Fin d → L)} (h : S ⊆ T) :
    massOf μ u S ≤ massOf μ u T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

omit [Fintype L] in
lemma massOf_union (μ : Weights W) (u : W → L → ℝ) (S T : Finset (Fin d → L)) :
    massOf μ u (S ∪ T) ≤ massOf μ u S + massOf μ u T := by
  unfold massOf
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

omit [Fintype L] [Fintype A] in
lemma massOf_cover (μ : Weights W) (u : W → L → ℝ) (I : Finset A)
    (S : A → Finset (Fin d → L)) :
    massOf μ u (I.biUnion S) ≤ ∑ i ∈ I, massOf μ u (S i) := by
  induction I using Finset.induction_on with
  | empty => simp [massOf]
  | @insert a I ha ih =>
    rw [biUnion_insert,sum_insert ha]
    exact (massOf_union _ _ _ _).trans (add_le_add_right ih _)

end Subthree.Labels
