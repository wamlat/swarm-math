import Subthree.LineThreshold

/-! Deleting and inserting a slot in a word factors the joint probability along that coordinate. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

def dropSlot (a : Fin (d+1) → L) (i : Fin (d+1)) := a ∘ i.succAbove

def putSlot (b : Fin d → L) (i : Fin (d+1)) (l : L) :=
  Fin.insertNth (α := fun _ => L) i l b

omit [Fintype L] in
lemma drop_put (b : Fin d → L) (i : Fin (d+1)) (l : L) :
    dropSlot (putSlot b i l) i = b :=
  Fin.removeNth_insertNth (α := fun _ => L) i l b

omit [Fintype L] in
lemma put_drop (a : Fin (d+1) → L) (i : Fin (d+1)) (l : L) :
    putSlot (dropSlot a i) i l = Function.update a i l :=
  Fin.insertNth_removeNth (α := fun _ => L) i l a

omit [Fintype L] [Fintype W] in
lemma slot_product (u : W → L → ℝ) (b : Fin d → L) (i : Fin (d+1)) (l : L) (x : W) :
    monomial u (putSlot b i l) x = monomial u b x * u x l := by
  unfold monomial putSlot
  rw [Fin.prod_univ_succAbove _ i,mul_comm]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

lemma slot_sum (g : (Fin (d+1) → L) → ℝ) (i : Fin (d+1)) :
    ∑ a, g a = ∑ b, ∑ l, g (putSlot b i l) := by
  rw [← (Fin.insertNthEquiv (fun _ => L) i).sum_comp g,Fintype.sum_prod_type,sum_comm]
  rfl

lemma Family.product_range (hf : Family μ u n k C) (b : Fin d → L) (x : W) :
    0 ≤ monomial u b x ∧ monomial u b x ≤ 1 :=
  ⟨prod_nonneg fun _ _ => hf.nonneg _ _,
    Finset.prod_le_one₀ (fun _ _ => hf.nonneg _ _) fun _ _ => hf.one _ _⟩

lemma Family.frequency_pos (hf : Family μ u n k C) (b : Fin d → L) :
    0 ≤ frequency μ u b := μ.mean_nonneg fun _ => (hf.product_range b _).1

end Subthree.Labels
