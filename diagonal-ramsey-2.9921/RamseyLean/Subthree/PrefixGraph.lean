import Subthree.PrefixExtension

/-! Restriction of the matched graph to an initial segment is exact for every graph and pair of rows. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}

def active (B : Input μ n) (r i : ℕ) (w : Pair W i) :=
  (lists B r true).found (lists B r false) i w

def around (B : Input μ n) (r i : ℕ) (w : Pair W i) :=
  (lists B r true).component (lists B r false) i w

def roots (B : Input μ n) (r i : ℕ) (w : Pair W i) :=
  (lists B r true).leaders (lists B r false) (order B r) i w

lemma active_extend (h : r ≤ s) (w : Pair W i) (a : Pos B r i) :
    embed B h i a ∈ active B s i w ↔ a ∈ active B r i w := by
  unfold active Lists.found
  rw [mem_matchSet,mem_matchSet]
  rfl

lemma around_extend (h : r ≤ s) (w : Pair W i) (a b : Pos B r i) :
    embed B h i a ∈ around B s i w (embed B h i b) ↔ a ∈ around B r i w b := by
  unfold around
  rw [Lists.component_mem,Lists.component_mem,link,link,(embed B h i).injective.eq_iff]
  exact and_congr (active_extend h w a) Iff.rfl

lemma root_iff (a : Pos B r i) :
    a ∈ roots B r i w ↔ a ∈ active B r i w ∧
      ∀ b ∈ around B r i w a, index a ≤ index b :=
  Lists.mem_leaders a

end Subthree.Frob.Prefix
