import Subthree.FiniteTails

/-! A count of matches with a fixed row can be broken into short lists
without changing the underlying sample. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W V I : Type} [Fintype W] [Fintype V] [DecidableEq I]
  {μ : Weights W} {ν : Weights V} {n k : ℕ} {C : ℝ}
  {f : W → Finset I} {g : V → Finset I}

lemma blocks {S : Finset I} (h : S.card ≤ k*n) :
    ∃ T : Fin k → Finset I, (∀ j, (T j).card ≤ n) ∧
      ∀ w : I → ℝ, (∑ l ∈ S, w l) = ∑ j, ∑ l ∈ T j, w l := by
  induction k generalizing S with
  | zero =>
    have hs := card_eq_zero.mp (show S.card = 0 by simpa using h)
    exact ⟨fun _ => ∅,by simp,by simp [hs]⟩
  | succ k ih =>
    obtain ⟨E,hE,he⟩ := exists_subset_card_eq (min_le_right n S.card)
    have ht : (S \ E).card ≤ k*n := by
      rw [card_sdiff_of_subset hE,he]
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨T,ht',he'⟩ := ih ht
    refine ⟨Fin.cons E T,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero,he] using min_le_left n S.card
      | succ i => simpa only [Fin.cons_succ] using ht' i
    intro w
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← he',add_comm (∑ l ∈ E, w l)]
    exact (sum_sdiff hE).symm

lemma sum_power (hk : 0 < k) {v : Fin k → ℝ} (hv : ∀ i, 0 ≤ v i) (p : ℕ) :
    (∑ i, v i)^p ≤ (k:ℝ)^p * ∑ i, (v i)^p := by
  obtain ⟨j,hj,h⟩ := univ.exists_max_image v ⟨⟨0,hk⟩,mem_univ _⟩
  have hl : (∑ i, v i) ≤ k*v j := by
    simpa using univ.sum_le_card_nsmul v (v j) h
  apply (pow_le_pow_left₀ (sum_nonneg fun i _ => hv i) hl p).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun i => (v i)^p) (fun i _ => pow_nonneg (hv i) _) hj) (by positivity)

lemma mean_sum (μ : Weights W) (z : W → Fin k → ℝ) :
    μ.mean (fun i => ∑ j, z i j) = ∑ j, μ.mean (fun i => z i j) := by
  simp only [Weights.mean,mul_sum]
  exact sum_comm

def count (T U : Finset I) : ℝ := ∑ l ∈ T, if l ∈ U then 1 else 0

lemma count_card (T U : Finset I) : count T U = (T ∩ U).card := by
  rw [count,← sum_filter,filter_mem_eq_inter]
  simp

lemma count_symm (T U : Finset I) : count T U = count U T := by
  rw [count_card,count_card,inter_comm]

lemma count_nn (T U : Finset I) : 0 ≤ count T U := by rw [count_card]; positivity

/-- The moment hypothesis is only imposed on sets of at most n labels. -/
def Short (μ : Weights W) (f : W → Finset I) (n : ℕ) (C : ℝ) :=
  ∀ S : Finset I, S.card ≤ n → ∀ p : ℕ, 0 < p →
    μ.mean (fun i => (count S (f i))^p) ≤ (C*p)^p

theorem Short.long (h : Short μ f n C) (hk : 0 < k) {S : Finset I} (hs : S.card ≤ k*n)
    {p : ℕ} (hp : 0 < p) :
    μ.mean (fun i => (count S (f i))^p) ≤ (k:ℝ)^p * (k * (C*p)^p) := by
  obtain ⟨T,ht,he⟩ := blocks hs
  have he' (i : W) : count S (f i) = ∑ j, count (T j) (f i) :=
    he (fun l => if l ∈ f i then 1 else 0)
  simp_rw [he']
  apply (μ.mean_mono (fun i => sum_power hk (fun j => count_nn (T j) (f i)) p)).trans
  rw [Weights.mean_scale,mean_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    univ.sum_le_card_nsmul (fun j => μ.mean fun i => (count (T j) (f i))^p)
      ((C*p)^p) (fun j _ => h _ (ht j) p hp)

end Labels
end Subthree
