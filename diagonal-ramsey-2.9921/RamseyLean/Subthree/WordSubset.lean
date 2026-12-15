import Subthree.WordClasses

/-! On every subfamily the prediction error and cost of the omitted words obey the same bounds. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {V : Type} [Fintype V] {ν : Weights V} {v : V → L → ℝ}
  {m e : ℕ} {D H : ℝ} {G : L → L → Prop}

lemma permits.replace_subset [DecidableEq W] (hp : permits μ u n G)
    (hg : Family ν v n m D) {f : W → ℝ} (h : ∀ x, |f x| ≤ 1)
    {g : V → ℝ} (h' : ∀ y, |g y| ≤ 1) {z : W → W} (hz : Known z f) {S : Finset (Fin d → L)}
    (hS : S ⊆ allowed G d) :
    |Samples.corr μ ν (selectCount u v S) f g -
      Samples.corr μ ν (selectCount (estimates μ z u) v S) f g| ≤
      √(tvSquare μ z u n d * momentCap m d D) := by
  rw [test_formula,test_formula,← sum_sub_distrib]
  simp only [← sub_mul]
  apply word_pairing hg h'
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (hS.trans (hp.subset d)) fun _ _ _ => sq_nonneg _)
  exact sum_le_sum fun a _ => (sq_abs _).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (tested_gap μ u hz h a) _)

lemma Family.restore (hf : Family μ u n k C) (hg : Family ν v n m D)
    {f : W → ℝ} (h : ∀ x, |f x| ≤ 1) {g : V → ℝ} (h' : ∀ y, |g y| ≤ 1)
    (G : L → L → Prop) (B : Fin d → Set L) :
    |Samples.corr μ ν (selectCount u v (choices G B)) f g -
      Samples.corr μ ν (selectCount u v (selected B)) f g| ≤
      √(massOf μ u (omitted G d) * momentCap m d D) := by
  let T := selected B \ choices G B
  have ht : T ⊆ omitted G d := by
    intro a ha
    obtain ⟨ha,hb⟩ := mem_sdiff.mp ha
    exact mem_filter.mpr ⟨mem_univ _,fun hc => hb (mem_inter.mpr
      ⟨ha,mem_filter.mpr ⟨mem_univ _,hc⟩⟩)⟩
  rw [test_formula,test_formula,← sum_sdiff (show choices G B ⊆ selected B from inter_subset_left),
    add_comm,sub_add_cancel_left,abs_neg]
  apply word_pairing hg h'
  apply le_trans _ (massOf_mono ht)
  exact sum_le_sum fun a _ => (sq_abs _).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (hf.tested_le h a) _)

end Subthree.Labels
