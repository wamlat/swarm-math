import Subthree.PathMarkedReindex

/-! Test the extended profiles of leaders from the original prefix. Their ordinals give all positions of that original record. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}
variable {k : ℕ} {h : q ≤ r} {A : Set (Fin k → Mark r)}

def ordinal (B : Input μ n) (q i : ℕ) (w : Pair W i) (a : Pos B q i) :=
  (before B q i w a).card

lemma ordinal_bij (B : Input μ n) (q i : ℕ) (w : Pair W i) :
    Set.BijOn (ordinal B q i w) (roots B q i w) (range (snapshot B q i w).size) := by
  refine ⟨fun _ ha => mem_range.mpr (before_lt ha),?_,?_⟩
  · intro a ha b hb he
    exact congrArg Subtype.val (place_inj B q i w
      (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩) (Fin.ext he))
  exact fun _ hl => root_at (mem_range.mp hl)

def extensionMark (B : Input μ n) (h : q ≤ r) (i : ℕ) (w : Pair W i) :=
  profile B r i w ∘ (embed B h i)

def tested (B : Input μ n) (h : q ≤ r) (A : Set (Fin k → Mark r)) (i : ℕ) (w : Pair W i) :=
  markedChoices (roots B q i w) (extensionMark B h i w) A

lemma extension_read (h : q ≤ r) {a : Pos B q i} (ha : a ∈ roots B q i w) :
    extensionMark B h i w a = (snapshot B r i w).entry (ordinal B q i w a) := by
  rw [ordinal,← ordinal_extend h w a,snapshot_entry ((roots_extend h w a).mpr ha)]
  rfl

end Subthree.Frob.Prefix
