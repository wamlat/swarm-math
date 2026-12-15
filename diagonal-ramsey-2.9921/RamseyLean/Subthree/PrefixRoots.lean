import Subthree.PrefixGraph

/-! A leader in an earlier list remains a leader in every longer prefix. No new position has a smaller index. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}

lemma roots_extend (h : r ≤ s) (w : Pair W i) (a : Pos B r i) :
    embed B h i a ∈ roots B s i w ↔ a ∈ roots B r i w := by
  rw [root_iff,root_iff,active_extend]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro he b hb
    exact he _ ((around_extend h w b a).mpr hb)
  intro he b hb
  by_contra! hm
  obtain ⟨q,rfl⟩ := (in_prefix h b).mpr (index_early h hm.le)
  exact hm.not_ge (he q ((around_extend h w q a).mp hb))

theorem roots_eq (B : Input μ n) (h : r ≤ s) (w : Pair W i) :
    (roots B r i w).map (embed B h i) = (roots B s i w).filter fun a => a.1.val ≤ r := by
  ext a
  rw [Finset.mem_map,mem_filter,← in_prefix h a]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨(roots_extend h w b).mpr hb,b,rfl⟩
  rintro ⟨ha,b,rfl⟩
  exact ⟨b,(roots_extend h w b).mp ha,rfl⟩

lemma around_index (w : Pair W i) {a b : Pos B r i} (ha : a ∈ roots B r i w)
    (hb : b ∈ around B r i w a) : a.1.val ≤ b.1.val :=
  le_of_not_gt fun ht => (index_lt ht).not_ge (((root_iff a).mp ha).2 b hb)

end Subthree.Frob.Prefix
