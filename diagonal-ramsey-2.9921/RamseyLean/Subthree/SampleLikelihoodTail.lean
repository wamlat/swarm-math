import Subthree.SampleProduct

/-! A large likelihood requires a large density at some draw. Its contribution uses only the second moment of a single density. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}

def Column.loss (c : Column ν) (n : ℕ) (Y : Fin t → V) :=
  c.ratio Y - min (n:ℝ) (c.ratio Y)

lemma Column.loss_nn (c : Column ν) (n : ℕ) (Y : Fin t → V) : 0 ≤ c.loss n Y :=
  sub_nonneg.mpr (min_le_right _ _)

lemma Column.loss_bound (c : Column ν) (hm : 0 < M) (hn : M^t ≤ n) (Y : Fin t → V) :
    c.loss n Y * M ≤ c.ratio Y * (∑ i, c.h (Y i)) := by
  by_cases h : ∀ i, c.h (Y i) ≤ M
  · have hu : c.ratio Y ≤ n := by
      apply le_trans _ hn
      simpa only [ratio,prod_const,card_univ,Fintype.card_fin] using
        prod_le_prod₀ (s := univ) (fun i _ => c.nn (Y i)) fun i _ => h i
    rw [loss,min_eq_right hu,sub_self,zero_mul]
    exact mul_nonneg (c.ratio_nn Y) (sum_nonneg fun _ _ => c.nn _)
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he : M ≤ ∑ j, c.h (Y j) := hi.le.trans (single_le_sum
    (f := fun j => c.h (Y j)) (fun _ _ => c.nn _) (mem_univ i))
  exact mul_le_mul (sub_le_self _ (le_min (Nat.cast_nonneg _) (c.ratio_nn Y))) he
    hm.le (c.ratio_nn Y)

lemma Column.loss_mean (c : Column ν) (hm : 0 < M) (hn : M^t ≤ n) :
    (draws t ν).mean (c.loss n) * M ≤ t * ν.mean (fun y => c.h y ^ 2) := by
  have hb := (draws t ν).mean_mono (c.loss_bound hm hn)
  rw [Weights.mean_right,c.iid t (fun Y => ∑ i, c.h (Y i)),Coupling.draws_sum,
    c.integrate] at hb
  simpa only [sq] using hb

end Subthree.Labels.Samples
