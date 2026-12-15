import Subthree.AliasError

/-! A summable majorant for the sample tail, starting just past
the last retained index. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

def budget (M : ℝ) (N n : ℕ) := M/((n:ℝ)+N)

variable {M : ℝ} {N : ℕ}

lemma budget_drop (hm : 0 ≤ M) (hn : 0 < N) (n : ℕ) :
    M/((n:ℝ)+N+1)^2 ≤ budget M N n - budget M N (n+1) := by
  have hh : 0 < (n:ℝ)+N := by positivity
  unfold budget
  rw [Nat.cast_succ,add_right_comm (n:ℝ) 1]
  have he : M/((n:ℝ)+N) - M/((n:ℝ)+N+1) =
      M/(((n:ℝ)+N)*((n:ℝ)+N+1)) := by field_simp; ring
  rw [he,pow_two]
  exact div_le_div_of_nonneg_left hm (by positivity)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

lemma budget_sum (hm : 0 ≤ M) (hn : 0 < N) :
    HasSum (fun n => budget M N n - budget M N (n+1)) (M/N) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+N) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (Nat.cast_nonneg N)) tendsto_natCast_atTop_atTop
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun n => le_trans (by positivity) (budget_drop hm hn n)) _).mpr
  simp only [sum_range_sub',budget,Nat.cast_zero,zero_add]
  simpa only [sub_zero] using (tendsto_const_nhds (x := M/(N:ℝ))).sub (ht.const_div_atTop M)

lemma tail_bound {f : ℕ → ℂ} (hn : 0 < N) (hm : 0 ≤ M)
    (he : ∀ n : ℕ, N ≤ n → ‖f n‖ ≤ M / ((n:ℝ)+1)^2) :
    Summable f ∧ ‖(∑' n, f n) - ∑ n ∈ Finset.range N, f n‖ ≤ M/N := by
  have ht := budget_sum hm hn
  have hh (n : ℕ) : ‖f (n+N)‖ ≤ budget M N n - budget M N (n+1) := by
    apply (he _ (Nat.le_add_left N n)).trans
    rw [Nat.cast_add]
    exact budget_drop hm hn n
  have hs : Summable (fun n => f (n+N)) := Summable.of_norm_bounded ht.summable hh
  have hf := (summable_nat_add_iff N).mp hs
  refine ⟨hf,?_⟩
  rw [← hf.sum_add_tsum_nat_add N,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum hh ht.summable).trans_eq ht.tsum_eq)


end Sampling

end Subthree.Marginal.Extreme
