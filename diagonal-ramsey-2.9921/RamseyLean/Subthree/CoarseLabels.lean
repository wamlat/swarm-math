import Subthree.MixedPrediction

/-! A fixed positive truncation scale gives a sparse approximant
with uniformly bounded row and column sums. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Labels Observe
open scoped Topology

namespace Mixed
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

variable {ω δ : ℝ}

lemma raised (h : ω ≤ δ) (x : ℝ) :
    (level ω x - level δ x)^2 ≤ shell ω δ x := by
  unfold level shell
  split
  · rename_i hx
    split
    · rw [sub_self,zero_pow (by decide : 2 ≠ (0:ℕ))]
      split <;> positivity
    rename_i hn
    rw [ite_eq_left ⟨hx,(not_le.mp hn).le⟩,sub_zero]
  rename_i hn
  simp [hn,show ¬ δ ≤ x from fun he => hn (h.trans he)]

lemma three (x a b y : ℝ) :
    (x-y)^2 ≤ 3*((x-a)^2 + (a-b)^2 + (b-y)^2) := by
  nlinarith only [sq_nonneg ((x-a)-(a-b)),sq_nonneg ((x-a)-(b-y)),
    sq_nonneg ((a-b)-(b-y))]

lemma low_error (S T R : L → L → ℝ) {a b E : ℝ} (h : ω ≤ δ)
    (hr : Trimmed S R δ a b E) :
    sumSq (fun l q => S l q - T l q - R l q) ≤
      3*(Residual.error S T ω + medium S ω δ + E) := by
  have hu (l q : L) := (three (S l q-T l q) (level ω (S l q)) (level δ (S l q)) (R l q)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (add_le_add_right (raised h (S l q)) _) _) (by norm_num))
  apply (sum_le_sum (s := univ) fun l _ => sum_le_sum (s := univ) fun q _ => hu l q).trans
  simp only [← mul_sum,sum_add_distrib,Residual.error,medium]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hr.loss _) (by norm_num)

def degree (a : L → ℝ) := (univ.filter fun l => a l ≠ 0).card

lemma degree_le {a : L → ℝ} (_hp : 0 < δ) (h : ∀ l, 0 ≤ a l)
    (hl : ∀ l, a l ≠ 0 → δ ≤ a l) : (degree a:ℝ) * δ ≤ ∑ l, a l := by
  unfold degree
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun l hm => hl l (mem_filter.mp hm).2)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => h i)

variable [DecidableEq L]

lemma trim_large (S : L → L → ℝ) (δ a b : ℝ) (l q : L)
    (h : trim S δ a b l q ≠ 0) : δ ≤ trim S δ a b l q := by
  unfold trim level at *
  split <;> simp_all

structure Sparse (R : L → L → ℝ) (δ H C : ℝ) : Prop where
  entries : ∀ l q, 0 ≤ R l q ∧ R l q ≤ C
  rows : ∀ l, ∑ q, R l q ≤ H
  cols : ∀ q, ∑ l, R l q ≤ H
  out : ∀ l, (degree (R l):ℝ)*δ ≤ H
  incoming : ∀ q, (degree (turn R q):ℝ)*δ ≤ H

theorem sparse {S : L → L → ℝ} {H E a : ℝ} (hc : 0 < C) (hs : ∀ l q, S l q ≤ C)
    (hd : 0 < δ) (ht : Trimmed S (trim S δ a a) δ H H E) :
    Sparse (trim S δ a a) δ H C := by
  let R := trim S δ a a
  have hn : ∀ l q, 0 ≤ R l q := fun l q => (ht.sub l q).1
  refine ⟨?_,ht.rows,ht.cols,?_,?_⟩
  · intro l q
    refine ⟨hn l q,(ht.sub l q).2.trans ?_⟩
    unfold level; split
    · exact hs _ _
    exact hc.le
  · exact fun l => (degree_le hd (hn l) (trim_large _ _ _ _ l)).trans (ht.rows l)
  exact fun q => (degree_le hd (fun l => hn l q)
    (fun l => trim_large _ _ _ _ l q)).trans (ht.cols q)

end Mixed
end Subthree
