import Subthree.JointEntropy

/-! Product weights on an arbitrary finite array of bits. A single
additional success constraint preserves product form. -/
noncomputable section
namespace Subthree.Coins
open Overlaps Real Finset Ent
variable {I : Type} [Fintype I] [DecidableEq I]
  {β : Weights Bool} {h : I → Bool → ℝ} {p B : ℝ} {w : I → ℝ}

def law (β : Weights Bool) (I : Type) [Fintype I] [DecidableEq I] : Weights (I → Bool) where
  mass z := ∏ i, β.mass (z i)
  nonneg _ := prod_nonneg fun _ _ => β.nonneg _
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun _ b => β.mass b)]
    simp only [β.total,prod_const_one]

def bit (b : Bool) : ℝ := if b then 1 else 0

lemma bit_nn (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]
lemma bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> norm_num [bit]

def joint (h : I → Bool → ℝ) (z : I → Bool) := ∏ i, h i (z i)

omit [DecidableEq I] in
lemma joint_nn (hh : ∀ i b, 0 ≤ h i b) (z : I → Bool) :
    0 ≤ joint h z := prod_nonneg fun _ _ => hh _ _

lemma mean_joint (β : Weights Bool) (h : I → Bool → ℝ) :
    (law β I).mean (joint h) = ∏ i, β.mean (h i) := by
  unfold Weights.mean
  rw [Fintype.prod_sum (κ := fun _ : I => Bool) (fun i b => β.mass b * h i b)]
  simp only [joint,law,prod_mul_distrib]

def mark (h : I → Bool → ℝ) (l : I) (i : I) (b : Bool) :=
  if l = i then bit b * h i b else h i b

omit [Fintype I] in
lemma mark_nn (hh : ∀ i b, 0 ≤ h i b) (l : I) (i : I) (b : Bool) :
    0 ≤ mark h l i b := by
  unfold mark
  split
  · exact mul_nonneg (bit_nn b) (hh i b)
  · exact hh i b

lemma joint_mark (h : I → Bool → ℝ) (l : I) (z : I → Bool) :
    joint (mark h l) z = bit (z l) * joint h z := by
  have e (i : I) : mark h l i (z i) = (if l = i then bit (z i) else 1) * h i (z i) := by
    by_cases hi : l = i <;> simp [mark,hi]
  simp only [joint,e,prod_mul_distrib,Fintype.prod_ite_eq]

end Subthree.Coins
