import Subthree.OriginalCounts

/-! Round a fractional label down on a uniform mesh. The rounded
value is an average of binary threshold indicators. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

open Ultra

def steps (m : ℕ) (x : ℝ) := ⌊((m+1:ℕ):ℝ)*x⌋₊

def bit (m : ℕ) (j : Fin (m+1)) (x : ℝ) : ℝ := if j.val < steps m x then 1 else 0

def rounded (m : ℕ) (x : ℝ) := allowance m * ∑ j, bit m j x

lemma bit_values (m : ℕ) (j : Fin (m+1)) (x : ℝ) :
    bit m j x = 0 ∨ bit m j x = 1 := by unfold bit; split <;> simp

lemma bit_bound (m : ℕ) (j : Fin (m+1)) {x : ℝ} (hx : 0 ≤ x) :
    bit m j x ≤ ((m+1:ℕ):ℝ)*x := by
  unfold bit
  split
  next h =>
    have he : 1 ≤ steps m x := Nat.succ_le_iff.mpr (Nat.zero_le _ |>.trans_lt h)
    exact (show (1:ℝ) ≤ (steps m x:ℝ) by exact_mod_cast he).trans (Nat.floor_le (by positivity))
  exact mul_nonneg (Nat.cast_nonneg _) hx

lemma rounded_eq (m : ℕ) {x : ℝ} (hu : x ≤ 1) :
    rounded m x = ((steps m x:ℝ) / ((m+1:ℕ):ℝ)) := by
  have hs : steps m x ≤ m+1 :=
    Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) hu)
  have he : (range (m+1)).filter (fun j => j < steps m x) = range (steps m x) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  unfold rounded bit
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < steps m x then (1:ℝ) else 0),
    sum_boole,he,card_range,allowance,Nat.cast_add,Nat.cast_one,one_div,inv_mul_eq_div]

lemma rounded_estimate (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ rounded m x ∧ rounded m x ≤ x ∧ (rounded m x-x)^2 ≤ allowance m * x := by
  rw [rounded_eq m hu]
  have hn : (0:ℝ) < ((m+1:ℕ):ℝ) := by positivity
  let r := (steps m x:ℝ) / ((m+1:ℕ):ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : r ≤ x := (div_le_iff₀ hn).mpr ((Nat.floor_le (mul_nonneg hn.le hx)).trans_eq
    (mul_comm _ _))
  have ht : x-r ≤ allowance m := by
    rw [sub_le_iff_le_add,show allowance m = 1/((m+1:ℕ):ℝ) by simp [allowance]]
    unfold r
    rw [← add_div,le_div_iff₀ hn,mul_comm,add_comm (1:ℝ)]
    exact (Nat.lt_floor_add_one (((m+1:ℕ):ℝ)*x)).le
  refine ⟨hr,hs,?_⟩
  rw [← neg_sub,neg_sq,sq]
  exact mul_le_mul ht (sub_le_self x hr) (sub_nonneg.mpr hs) (allowance_pos m).le

end Padded
end Subthree.Frob
