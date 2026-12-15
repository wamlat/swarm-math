import Subthree.PrefixMarkClass

/-! Subtracting the count on the local class gives the exact number allowed by the separation rule. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}

def outside (B : Input μ n) (h : r ≤ s) (j : Fin (s+1)) (i : ℕ) :=
  permittedCount ((lists B s true).distinctGroups (lists B s false) i)
    (embed B h i) (coordinate B j i) ((lists B s true).f i) ((lists B s false).f i)

abbrev totalKernel (A : ListPair μ n) := (A.rows true).matchKernel (A.rows false)

lemma outside_eq (B : Input μ n) (h : r ≤ s) (j : Fin (s+1)) (i : ℕ)
    (l : Pos B r i) (x y : W i) :
    outside B h j i l x y =
      totalKernel (B j.val) i x y - profile B s i (x,y) (embed B h i l) j := by
  rw [profile_class,← Bits.class_count ((B j.val).binary true i)
    ((B j.val).binary false i)]
  unfold totalKernel Lists.matchKernel matchesAt outside permittedCount
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  have he : (lists B s true).distinctGroups (lists B s false) i (embed B h i l)
      (coordinate B j i b) ↔ b ∉ adjacent B j i (embed B h i l) := Iff.rfl
  by_cases ha : b ∈ adjacent B j i (embed B h i l)
  · simp [he,ha,inClass]
  simp only [he,ha,not_false_eq_true,↓reduceIte,inClass,zero_mul,sub_zero]
  rfl

end Subthree.Frob.Prefix
