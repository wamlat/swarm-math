import Subthree.JointTail

/-! A packing step for trimming large joint frequencies. If every
batch of at most n entries has total at most nδ/2, and every entry
we count is at least δ, then all the exceptional rows fit in a single
batch. This avoids integration of a distribution of row sums. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W I J : Type} [Fintype W] {μ : Weights W}
  {n k m : ℕ} {C D : ℝ} {f : W → I → ℝ} {h : W → J → ℝ}

variable [DecidableEq I]

lemma batch_all (d : I → ℕ) (S : Finset I) (hd : ∀ l ∈ S, d l ≤ n)
    (h : ∀ B ⊆ S, (∑ l ∈ B, d l) ≤ n → 2*(∑ l ∈ B, d l) ≤ n) :
    (∑ l ∈ S, d l) ≤ n := by
  let U := S.powerset.filter fun B => (∑ l ∈ B, d l) ≤ n
  have he : ∅ ∈ U := by simp [U]
  obtain ⟨B,hB,hmax⟩ := U.exists_max_image card ⟨_,he⟩
  obtain ⟨hbs,hbn⟩ := mem_filter.mp hB
  have hb := mem_powerset.mp hbs
  have h₁ := h B hb hbn
  have hsb : S ⊆ B := by
    intro i hi
    by_contra h0
    have h₂ := h {i} (singleton_subset_iff.mpr hi) (by simpa using hd i hi)
    rw [sum_singleton] at h₂
    have hi' : insert i B ∈ U :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hb),by rw [sum_insert h0]; omega⟩
    have hu := hmax _ hi'
    rw [card_insert_of_notMem h0] at hu
    omega
  rwa [Subset.antisymm hsb hb]

omit [DecidableEq I] in
lemma count_weight {d : I → ℕ} {s : I → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (low : ∀ l, δ*(d l) ≤ s l) {B : Finset I}
    (bound : (∑ l ∈ B, s l) ≤ n*δ/2) :
    2 * (∑ l ∈ B, d l) ≤ n := by
  have hh := (sum_le_sum (s := B) fun l _ => low l).trans bound
  rw [← mul_sum,← Nat.cast_sum] at hh
  have he : (2:ℝ) * (↑(∑ l ∈ B, d l):ℝ) ≤ n := by
    apply le_of_mul_le_mul_left _ hδ
    linarith only [hh]
  exact_mod_cast he

theorem pack_total {d : I → ℕ} {s : I → ℝ} {δ b : ℝ} (hδ : 0 < δ) (hb : b ≤ n*δ/2)
    (low : ∀ l, δ*(d l) ≤ s l) {S : Finset I} (hd : ∀ l ∈ S, d l ≤ n)
    (bound : ∀ B ⊆ S, (∑ l ∈ B, d l) ≤ n → (∑ l ∈ B, s l) ≤ b) :
    (∑ l ∈ S, s l) ≤ b := by
  apply bound S (Subset.refl _)
  exact batch_all d S hd fun B hi hu => count_weight hδ low ((bound B hi hu).trans hb)

end Labels
end Subthree
