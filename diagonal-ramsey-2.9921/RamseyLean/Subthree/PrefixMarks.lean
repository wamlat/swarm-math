import Subthree.PrefixRoots

/-! A finite mark counts, in each input list, the members of a leader’s matched neighbourhood. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}

abbrev Mark (r : ℕ) := Fin (r+1) → ℕ

def truncate (h : r ≤ s) (v : Mark s) : Mark r := fun j => v (Fin.castLE (Nat.succ_le_succ h) j)

def markOf (B : Input μ n) (r i : ℕ) (T : Finset (Pos B r i)) : Mark r :=
  fun j => (T.filter (fun t => t.1 = j)).card

def profile (B : Input μ n) (r i : ℕ) (w : Pair W i) (a : Pos B r i) : Mark r :=
  markOf B r i (around B r i w a)

lemma profile_pos {a : Pos B r i} (ha : a ∈ roots B r i w) : 0 < profile B r i w a a.1 :=
  card_pos.mpr ⟨a,mem_filter.mpr ⟨Lists.self_component ((root_iff a).mp ha).1,rfl⟩⟩

lemma profile_support {a : Pos B r i} (ha : a ∈ roots B r i w)
    (j : Fin (r+1)) (hj : profile B r i w a j ≠ 0) : a.1.val ≤ j.val := by
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hj)
  rw [← (mem_filter.mp hb).2]
  exact around_index w ha (mem_filter.mp hb).1

end Subthree.Frob.Prefix
