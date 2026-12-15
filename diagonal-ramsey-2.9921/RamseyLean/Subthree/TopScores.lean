import Subthree.CountTails

/-! A support of at most m labels is sufficient to maximize any
nonnegative linear functional on the fractional knapsack with unit
costs. The result will be applied to an exponential derivative. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W V I : Type} [Fintype W] [Fintype V] [DecidableEq I]
  {μ : Weights W} {ν : Weights V} {n k : ℕ} {C : ℝ}
  {f : W → Finset I} {g : V → Finset I}

lemma top_scores (q : I → ℝ) {m : ℕ} (S : Finset I) (hm : m ≤ S.card) :
    ∃ T ⊆ S, T.card = m ∧ ∀ i ∈ T, ∀ j ∈ S, j ∉ T → q j ≤ q i := by
  induction m generalizing S with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ m ih =>
    obtain ⟨a,ha,hh⟩ := S.exists_max_image q (card_pos.mp (by omega))
    obtain ⟨T,ht,he,hq⟩ := ih (S.erase a) (by rw [card_erase_of_mem ha]; omega)
    have h0 : a ∉ T := fun h => notMem_erase _ _ (ht h)
    refine ⟨insert a T,insert_subset ha (ht.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem h0,he]
    intro i hi j hj hj'
    rcases mem_insert.mp hi with rfl|hi
    · exact hh j hj
    have hn := not_or.mp (mt mem_insert.mpr hj')
    exact hq i hi j (mem_erase.mpr ⟨hn.1,hj⟩) hn.2

variable [Fintype I]

lemma round (q z : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hz : ∀ i, 0 ≤ z i) (h1 : ∀ i, z i ≤ 1)
    {m : ℕ} (hm : 0 < m) (hs : ∑ i, z i ≤ m) :
    ∃ T : Finset I, T.card ≤ m ∧ ∑ i, z i*q i ≤ ∑ i ∈ T, q i := by
  rcases le_total (univ : Finset I).card m with h|h
  · exact ⟨univ,h,sum_le_sum fun i _ => mul_le_of_le_one_left (hq i) (h1 i)⟩
  obtain ⟨T,_,he,ht⟩ := top_scores q univ h
  obtain ⟨a,ha,hl⟩ := T.exists_min_image q (card_pos.mp (he.symm ▸ hm))
  refine ⟨T,he.le,?_⟩
  have h₁ : ∑ i ∈ univ \ T, z i*q i ≤ (∑ i ∈ univ \ T, z i)*q a := by
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (ht a ha i (mem_univ _) (mem_sdiff.mp hi).2) (hz i)
  have h₂ : ∑ i ∈ T, z i*q i ≤ ∑ i ∈ T, (q i - (1-z i)*q a) := by
    apply sum_le_sum
    intro i hi
    linarith only [mul_le_mul_of_nonneg_left (hl i hi) (sub_nonneg.mpr (h1 i))]
  rw [sum_sub_distrib,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,he] at h₂
  have he' := sum_sdiff (f := z) (subset_univ T)
  rw [← sum_sdiff (f := fun i => z i*q i) (subset_univ T)]
  have hh := mul_le_mul_of_nonneg_right (he'.trans_le hs) (hq a)
  linarith only [h₁,h₂,hh]

end Labels
end Subthree
