import Subthree.PrefixCosts

/-! Concatenate lists indexed by different finite types without identifying any positions. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {r : ℕ} {I : Fin r → Type} [∀ j, Fintype (I j)]
  {a : Fin r → ℕ} {b : Fin r → ℝ} {f : ∀ j, W → I j → ℝ}

lemma collect_tails (hr : 0 < r) (hf : ∀ j, Family μ (f j) n (a j) (b j)) :
    smallSums μ (collectRows f) n (collectCost b) := by
  intro S hs p hp
  simp_rw [partial_collect]
  apply (μ.mean_mono fun x => sum_power hr
    (fun j => ps_nn (hf j).nonneg (sliceOf S j) x) p).trans
  rw [Weights.mean_scale,mean_sum]
  apply le_trans _ (collect_moment hr (fun j => (hf j).constant) hp)
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => (hf j).tails _ ((slice_le S j).trans hs) _ hp) (by positivity)

theorem collect_family (hr : 0 < r) (hf : ∀ j, Family μ (f j) n (a j) (b j)) :
    Family μ (collectRows f) n (∑ j, a j) (collectCost b) := by
  let j : Fin r := ⟨0,hr⟩
  have hb := fun i => (hf i).constant
  refine ⟨(hf j).power,(hf j).width.trans_le (single_le_sum (f := a)
    (fun i _ => Nat.zero_le _) (mem_univ j)),(hb j).trans_le (collect_le hr hb j),?_,
    fun x t => (hf t.1).nonneg x t.2,fun x t => (hf t.1).one x t.2,
    fun t => ((hf t.1).rare t.2).trans (div_le_div_of_nonneg_right (collect_le hr hb t.1)
      (Nat.cast_nonneg _)),?_,collect_tails hr hf⟩
  · rw [Fintype.card_sigma,sum_mul]
    exact sum_le_sum fun i _ => (hf i).size
  intro x
  rw [Fintype.sum_sigma,sum_mul,Nat.cast_sum]
  exact sum_le_sum fun i _ => (hf i).length x

end Subthree.Labels
