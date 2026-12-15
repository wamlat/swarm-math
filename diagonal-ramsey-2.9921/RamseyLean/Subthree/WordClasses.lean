import Subthree.WordFirstMoment

/-! Restricting a list to a class of labels commutes with prediction. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {V : Type} [Fintype V] {ν : Weights V} {v : V → L → ℝ}
  {m e : ℕ} {D H : ℝ} {G : L → L → Prop}

def inClass (u : W → L → ℝ) (B : Set L) (x : W) (l : L) := if l ∈ B then u x l else 0

lemma Family.in_class (h : Family μ u n k C) (B : Set L) :
    Family μ (inClass u B) n k C := by
  apply Padded.dominated h
  intro x l
  unfold inClass
  split <;> simp [h.nonneg]

omit [Fintype L] in
lemma estimate_class [DecidableEq W] (μ : Weights W) (z : W → W) (u : W → L → ℝ)
    (B : Set L) : estimates μ z (inClass u B) = inClass (estimates μ z u) B := by
  funext x l
  by_cases h : l ∈ B <;> simp [inClass,estimates,Observe.project,h,Weights.mean_const]

def selected (B : Fin d → Set L) := univ.filter fun a : Fin d → L => ∀ j, a j ∈ B j

def choices (G : L → L → Prop) (B : Fin d → Set L) := selected B ∩ allowed G d

omit [Fintype W] [Fintype V] in
lemma selected_prod (u : W → L → ℝ) (v : V → L → ℝ) (B : Fin d → Set L) (x : W) (y : V) :
    selectCount u v (selected B) x y = ∏ j, matchesAt (inClass u (B j)) v x y := by
  unfold selectCount selected matchesAt
  rw [sum_filter,Fintype.prod_sum (κ := fun _ : Fin d => L)]
  refine sum_congr rfl fun a _ => ?_
  split
  · rename_i h
    rw [monomial,monomial,← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by simp [inClass,h j]
  rename_i h
  push Not at h
  obtain ⟨j,hj⟩ := h
  exact (prod_eq_zero (mem_univ j) (by simp [inClass,hj])).symm

end Subthree.Labels
