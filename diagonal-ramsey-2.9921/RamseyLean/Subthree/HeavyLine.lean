import Subthree.HeavyBudget

/-! A line with light base has fewer than n heavy completions. The short estimate therefore controls the whole heavy part of that line. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

def minimal (μ : Weights W) (u : W → L → ℝ) (n d : ℕ) :=
  univ.filter fun a : Fin (d+1) → L =>
    barrier n (d+1) ≤ frequency μ u a ∧
      ∀ i, frequency μ u (dropSlot a i) < barrier n d

lemma Family.heavy_cost (hf : Family μ u n k C) (hd : 0 < d) (hr : room n d C)
    (b : Fin d → L) (i : Fin (d+1)) :
    ∑ l ∈ univ.filter (fun l => putSlot b i l ∈ minimal μ u n d),
      frequency μ u (putSlot b i l) ≤ n * barrier n (d+1) := by
  let S := univ.filter (fun l => putSlot b i l ∈ minimal μ u n d)
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    have hb := (mem_filter.mp (mem_filter.mp hx).2).2.2 i
    rw [drop_put] at hb
    apply le_of_lt
    apply hf.slot_budget hd hr hb.le i
    by_contra! h
    obtain ⟨T,ht,he⟩ := exists_subset_card_eq h.le
    have hu : ∑ _l ∈ T, barrier n (d+1) ≤ ∑ l ∈ T, frequency μ u (putSlot b i l) :=
      sum_le_sum fun l hl => (mem_filter.mp (mem_filter.mp (ht hl)).2).2.1
    rw [sum_const,nsmul_eq_mul,he] at hu
    exact (hf.slot_budget hd hr hb.le i he.le).not_ge hu
  rw [show univ.filter (fun l => putSlot b i l ∈ minimal μ u n d) = ∅ from
    not_nonempty_iff_eq_empty.mp hs,sum_empty]
  exact mul_nonneg (Nat.cast_nonneg _) (barrier_pos hf.power _).le

end Subthree.Labels
