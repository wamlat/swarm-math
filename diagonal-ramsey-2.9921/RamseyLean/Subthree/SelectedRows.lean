import Subthree.ExceptionalSum

/-! For rows with large selected sums, take the union of their selected
column labels and bound the cross terms by positivity. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W I J : Type} [Fintype W] {μ : Weights W}
  {n k m : ℕ} {C D : ℝ} {f : W → I → ℝ} {h : W → J → ℝ}

variable [Fintype I] [Fintype J]

def rowSum (M : I → J → ℝ) (T : I → Finset J) (l : I) := ∑ q ∈ T l, M l q

omit [Fintype I] [Fintype J] in
lemma block_sum (μ : Weights W) (n : ℕ) (f : W → I → ℝ) (h : W → J → ℝ)
    (B : Finset I) (U : Finset J) :
    ∑ l ∈ B, ∑ q ∈ U, joint μ n f h l q =
      n*μ.mean (fun i => partialSum f B i * partialSum h U i) := by
  simp only [joint_sums,partialSum,sum_mul,mean_fin,mul_sum]
  exact sum_comm

variable [DecidableEq J]

lemma Family.covered (hf : Family μ f n k C) (hh : Family μ h n m D)
    (T : I → Finset J) (B : Finset I) :
    ∑ l ∈ B, rowSum (joint μ n f h) T l ≤
      n*μ.mean (fun i => partialSum f B i * partialSum h (B.biUnion T) i) := by
  rw [← block_sum]
  apply sum_le_sum
  intro l hl
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun q hq => mem_biUnion.mpr ⟨l,hl,hq⟩
  exact fun q _ _ => (hf.joint_bound hh l q).1

lemma Family.heavy_batch (hf : Family μ f n k C) (hh : Family μ h n m D)
    (T : I → Finset J) {B : Finset I}
    (hn : (∑ l ∈ B, (T l).card) ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (heavy : ∀ l ∈ B, 2*C*t < rowSum (joint μ n f h) T l) :
    ∑ l ∈ B, rowSum (joint μ n f h) T l ≤ n * (20*fee C D t) := by
  have hpos := hf.constant
  have hl (l) (hl : l ∈ B) : 1 ≤ (T l).card := by
    refine card_pos.mpr (nonempty_iff_ne_empty.mpr ?_)
    intro h0
    have hv := heavy l hl
    simp only [rowSum,h0,sum_empty] at hv
    exact (show 0 ≤ 2*C*t by positivity).not_gt hv
  have hb : B.card ≤ n := by
    simpa using (sum_le_sum (s := B) (f := fun _ => (1:ℕ)) hl).trans hn
  have hu : (B.biUnion T).card ≤ n := card_biUnion_le.trans hn
  have he := (hf.covered hh T B).trans (mul_le_mul_of_nonneg_left
    (hf.batch hh hb hu ht) (Nat.cast_nonneg _))
  have hg := sum_le_sum (s := B) (fun l hl => (heavy l hl).le)
  rw [sum_const,nsmul_eq_mul] at hg
  have hp : (0:ℝ) < n := by exact_mod_cast hf.power
  rw [mul_add,mul_left_comm (n:ℝ) t,mul_left_comm (n:ℝ) (B.card:ℝ),mul_div_cancel₀ _ hp.ne'] at he
  linarith only [he,hg]

variable [DecidableEq I]

theorem Family.exceptional (hf : Family μ f n k C) (hh : Family μ h n m D)
    {δ t : ℝ} (hd : 0 < δ) (ht : 0 ≤ t) (ht' : 20*fee C D t ≤ δ/2)
    (hs : shortCost n C D < n*δ) :
    let M := joint μ n f h
    let T := fun l => high (M l) δ
    let S := univ.filter fun l => 2*C*t < rowSum M T l
    ∑ l ∈ S, rowSum M T l ≤ n * (20*fee C D t) := by
  intro M T S
  have low (l) : δ*((T l).card:ℝ) ≤ rowSum M T l := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq => (mem_filter.mp hq).2
  have hb : n*(20*fee C D t) ≤ n*δ/2 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg _)
  apply pack_total (d := fun l => (T l).card) hd hb low
  · exact fun l _ => (hf.degree hh l hs).le
  intro B hi hn
  exact hf.heavy_batch hh T hn ht fun l hl => (mem_filter.mp (hi hl)).2

end Labels
end Subthree
