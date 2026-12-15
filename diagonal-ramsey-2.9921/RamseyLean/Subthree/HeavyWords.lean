import Subthree.HeavySchwarz

/-! Allow an arbitrary pair restriction, inherited by deleting slots. A heavy word either crosses the barrier for the first time or extends a shorter heavy word. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

def fits (R : L → L → Prop) (a : Fin d → L) :=
  ∀ i j, i ≠ j → R (a i) (a j)

def large (μ : Weights W) (u : W → L → ℝ) (n d : ℕ) (R : L → L → Prop) :=
  univ.filter fun a : Fin d → L => fits R a ∧ barrier n d ≤ frequency μ u a

omit [Fintype L] in
lemma fits.drop {R : L → L → Prop} {a : Fin (d+1) → L} (h : fits R a) (i : Fin (d+1)) :
    fits R (dropSlot a i) :=
  fun _ _ hj => h _ _ (Fin.succAbove_right_injective.ne hj)

lemma large_subset (μ : Weights W) (u : W → L → ℝ) (n d : ℕ) (R : L → L → Prop) :
    large μ u n (d+1) R ⊆ minimal μ u n d ∪
      univ.biUnion (extensions (large μ u n d R)) := by
  intro a ha
  obtain ⟨_,hs,hb⟩ := mem_filter.mp ha
  by_cases h : ∀ i, frequency μ u (dropSlot a i) < barrier n d
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hb,h⟩)
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,
    mem_filter.mpr ⟨mem_univ _,hs.drop i,hi⟩⟩⟩)

end Subthree.Labels
