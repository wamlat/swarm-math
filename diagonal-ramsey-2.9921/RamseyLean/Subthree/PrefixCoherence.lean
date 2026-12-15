import Subthree.PrefixOrder

/-! Enumerating the group leaders commutes with restriction, including the zero tail. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}

lemma root_at {k : ℕ} (hk : k < (snapshot B r i w).size) :
    ∃ a ∈ roots B r i w, (before B r i w a).card = k := by
  let e := enumerate B r i w
  let j : Fin (roots B r i w).card := ⟨k,hk⟩
  exact ⟨_,(e.symm j).property,congrArg Fin.val (e.apply_symm_apply j)⟩

lemma snapshot_ne {k : ℕ} (hk : k < (snapshot B r i w).size) :
    (snapshot B r i w).entry k ≠ 0 := by
  obtain ⟨a,ha,rfl⟩ := root_at hk
  rw [snapshot_entry ha]
  exact fun he => (profile_pos ha).ne' (congrFun he a.1)

lemma size_mono (B : Input μ n) (h : r ≤ s) (w : Pair W i) :
    (snapshot B r i w).size ≤ (snapshot B s i w).size := by
  have he := congrArg Finset.card (roots_eq B h w)
  rw [card_map] at he
  exact he.trans_le (card_filter_le _ _)

theorem entry_extend (B : Input μ n) (h : r ≤ s) (w : Pair W i) (k : ℕ) :
    truncate h ((snapshot B s i w).entry k) = (snapshot B r i w).entry k := by
  by_cases hk : k < (snapshot B r i w).size
  · obtain ⟨a,ha,rfl⟩ := root_at hk
    have he := snapshot_entry ((roots_extend h w a).mpr ha)
    rw [ordinal_extend] at he
    rw [he,snapshot_entry ha,profile_extend]
  rw [show (snapshot B r i w).entry k = 0 from dite_eq_right hk]
  by_cases hj : k < (snapshot B s i w).size
  · obtain ⟨a,ha,rfl⟩ := root_at hj
    rw [snapshot_entry ha]
    by_contra ht
    obtain ⟨b,rfl⟩ := (in_prefix h a).mpr ((truncate_ne h ha).mp ht)
    rw [ordinal_extend] at hk
    exact hk (before_lt ((roots_extend h w b).mp ha))
  rw [Snapshot.entry,dite_eq_right hj]
  rfl

end Subthree.Frob.Prefix
