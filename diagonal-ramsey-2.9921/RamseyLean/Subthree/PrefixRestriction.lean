import Subthree.PrefixMarks

/-! The mark of an old leader in a longer prefix restricts to its original mark coordinate by coordinate. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}

lemma profile_extend (h : r ≤ s) (w : Pair W i) (a : Pos B r i) :
    truncate h (profile B s i w (embed B h i a)) = profile B r i w a := by
  ext j
  unfold truncate profile markOf
  symm
  apply card_bij (fun t _ => embed B h i t)
  · intro b hb
    obtain ⟨hl,he⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨(around_extend h w b a).mpr hl,congrArg (Fin.castLE _) he⟩
  · exact fun _ _ _ _ he => (embed B h i).injective he
  intro b hb
  obtain ⟨hl,he⟩ := mem_filter.mp hb
  obtain ⟨q,rfl⟩ := (in_prefix h b).mpr (by rw [he]; exact Nat.le_of_lt_succ j.isLt)
  exact ⟨q,mem_filter.mpr ⟨(around_extend h w q a).mp hl,Fin.ext (congrArg (@Fin.val (s+1)) he)⟩,rfl⟩

lemma truncate_ne (h : r ≤ s) {a : Pos B s i} (ha : a ∈ roots B s i w) :
    truncate h (profile B s i w a) ≠ 0 ↔ a.1.val ≤ r := by
  constructor
  · contrapose!
    intro ht
    ext j
    exact by_contra fun hj =>
      (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) ht).not_ge (profile_support ha _ hj)
  intro he hz
  have hb := congrFun hz (⟨a.1.val,Nat.lt_succ_of_le he⟩ : Fin (r+1))
  exact (profile_pos ha).ne' hb

end Subthree.Frob.Prefix
