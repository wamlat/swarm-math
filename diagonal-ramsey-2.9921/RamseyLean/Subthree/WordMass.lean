import Subthree.WordOmissions

/-! The heavy part can be discarded for the predicted list without imposing any pair restrictions. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {V : Type} [Fintype V] {ν : Weights V} {v : V → L → ℝ}
  {m e : ℕ} {D H : ℝ} {G : L → L → Prop}

lemma Family.omitted_bound (hf : Family μ u n k C) (e : ℕ) (hg : holes G ≤ H*(n:ℝ)^3) :
    massOf μ u (omitted G (e+2)) ≤ lightBill k e H n +
      massOf μ u (large μ u n (e+2) (fun _ _ => True)) := by
  let S := omitted G (e+2)
  let T := large μ u n (e+2) (fun _ _ => True)
  have hh : S ⊆ (S \ T) ∪ T := by intro a; simp; tauto
  apply (massOf_mono hh).trans
  apply (massOf_union _ _ _ _).trans
  refine add_le_add_left (le_trans ?_ (hf.omitted_cost e hg)) _
  have hl (a) (ha : a ∈ S \ T) : frequency μ u a ^ 2 ≤ barrier n (e+2) ^ 2 := by
    apply pow_le_pow_left₀ (hf.frequency_pos a)
    exact le_of_not_ge fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr
      ⟨mem_univ _,fun _ _ _ => trivial,h⟩)
  have hb := (S \ T).sum_le_card_nsmul _ _ hl
  rw [nsmul_eq_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
    (sq_nonneg _))

end Subthree.Labels
