import Subthree.PrefixRecord

/-! Order the leaders consecutively using the number of leaders preceding each of them. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {a b : Pos B r i}

def before (B : Input μ n) (r i : ℕ) (w : Pair W i) (a : Pos B r i) :=
  (roots B r i w).filter fun b => index b < index a

lemma before_mem : b ∈ before B r i w a ↔ b ∈ roots B r i w ∧ index b < index a := mem_filter

lemma before_order (ha : a ∈ roots B r i w) (h : index a < index b) :
    (before B r i w a).card < (before B r i w b).card := by
  apply card_lt_card
  constructor
  · intro c hc
    obtain ⟨hc,ht⟩ := before_mem.mp hc
    exact before_mem.mpr ⟨hc,ht.trans h⟩
  intro he
  exact (lt_irrefl _) (before_mem.mp (he (before_mem.mpr ⟨ha,h⟩))).2

lemma before_lt (ha : a ∈ roots B r i w) : (before B r i w a).card < (roots B r i w).card := by
  exact card_lt_card ⟨filter_subset _ _,fun he => (lt_irrefl _) (before_mem.mp (he ha)).2⟩

def place (B : Input μ n) (r i : ℕ) (w : Pair W i) (a : ↥(roots B r i w)) :
    Fin (roots B r i w).card :=
  ⟨(before B r i w a.val).card,before_lt a.property⟩

lemma place_inj (B : Input μ n) (r i : ℕ) (w : Pair W i) :
    Function.Injective (place B r i w) := by
  intro a b h
  have he := congrArg Fin.val h
  apply Subtype.ext
  apply index_inj B r i
  exact le_antisymm (le_of_not_gt fun hb => (before_order b.property hb).ne he.symm)
    (le_of_not_gt fun ha => (before_order a.property ha).ne he)

end Subthree.Frob.Prefix
