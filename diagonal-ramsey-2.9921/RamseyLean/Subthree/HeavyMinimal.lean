import Subthree.HeavyLine

/-! The squared mass of tuples crossing the barrier for the first time tends to zero at every fixed order above two. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

def massOf (μ : Weights W) (u : W → L → ℝ) (S : Finset (Fin d → L)) :=
  ∑ a ∈ S, frequency μ u a ^ 2

omit [Fintype L] in
lemma massOf_pos (μ : Weights W) (u : W → L → ℝ) (S : Finset (Fin d → L)) :
    0 ≤ massOf μ u S := sum_nonneg fun _ _ => sq_nonneg _

theorem Family.minimal_bound (hf : Family μ u n k C) (hd : 2 ≤ d) (hr : room n d C)
    (ht : 2*widthAt n k d^d ≤ n) :
    massOf μ u (minimal μ u n d) ≤ lineCost k d C n := by
  let B := n * barrier n (d+1)
  have hp : 0 < B := mul_pos (Nat.cast_pos.mpr hf.power) (barrier_pos hf.power _)
  let S := minimal μ u n d
  let w a := (if a ∈ S then frequency μ u a else 0) / B
  have hw : Lines w := by
    constructor
    · intro a
      apply div_nonneg _ hp.le
      split
      · exact hf.frequency_pos _
      exact le_rfl
    intro a i
    simp only [w,← sum_div,div_le_one hp,← put_drop,← sum_filter]
    exact hf.heavy_cost (by omega) hr (dropSlot a i) i
  apply le_trans _ (hw.weighted hf hd ht)
  change massOf μ u S ≤ B * _
  apply le_of_eq
  rw [mul_sum,massOf,← sum_filter_of_ne (s := univ) (p := fun a => a ∈ S)]
  · simp only [filter_mem_eq_inter,univ_inter]
    apply sum_congr rfl
    intro a ha
    rw [show w a = frequency μ u a / B by simp [w,ha]]
    field_simp
  intro a _ h
  by_contra hn
  exact h (by simp [w,hn])

end Subthree.Labels
