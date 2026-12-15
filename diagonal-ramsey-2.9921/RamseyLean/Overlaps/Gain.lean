module

public import Overlaps.Moments
public import Overlaps.Tails

/-! Uniform finite version of the odd-power gain lemma. -/

@[expose] public section
noncomputable section
namespace Overlaps
open Param

/-- Lemma 2 of the short manuscript, with explicit quantifiers
instead of little-o notation. Use q = two or q = single u v hu hv. -/
theorem odd_power_gain (q : Profile) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ m ≥ N, ∀ {ι : Type*} [Fintype ι] (μ : Weights ι)
      (X Y d e : ι → ι → ℝ) (E : ι → ι → Prop) [DecidableRel E],
      Gram X → Gram Y → (∀ i j, Y i j ∈ q.second) →
      (∀ i j, |d i j-1| ≤ κ) → (∀ i j, |e i j-1| ≤ κ) →
      μ.avg (fun i j => D m (4*s*X i j) + D m (4*s*Y i j)) ≤ C →
      μ.avg (fun i j => if E i j then 0 else 1) ≤ κ →
      1 - ε ≤ μ.avg (fun i j => if E i j then
        q.gain m (d i j*X i j) (e i j*Y i j) else 0) := by
  have hbudget := budget_pos hC
  let r := ε/2 / budget C
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨N, k, B, hk, hb, H⟩ := q.uniform_error hr
  refine ⟨max 7 N, min k (ε/2/B), lt_min hk (by positivity), ?_⟩
  intro m hm ι inst μ X Y d e E dec hx hy hy' hd he hbound hbad
  have h7 := (max_le_iff.mp hm).1
  have hn := (max_le_iff.mp hm).2
  have hu := μ.avg_mono fun i j => H m hn (X i j) (Y i j) (d i j) (e i j) (hy' i j)
    (le_min_iff.mp (hd i j)).1 (le_min_iff.mp (he i j)).1 (E i j)
  rw [Weights.avg_add, Weights.avg_add, Weights.avg_scale, Weights.avg_scale] at hu
  have hb' := (le_div_iff₀ hb).mp (le_min_iff.mp hbad).2
  have hj := mul_le_mul_of_nonneg_left (avg_J μ hx hy h7 hbound) hr.le
  rw [show r * budget C = ε/2 from div_mul_cancel₀ _ hbudget.ne'] at hj
  linarith only [hu, hb', hj, avg_U μ q hx hy m]

/-- This version accepts the actual moment bound given by maximality. -/
lemma D_transfer (m : ℕ) (x : ℝ) {d : ℝ} (hd : 4*s ≤ d) :
    D m (4*s*x) ≤ 1 + D m (d*x) := by
  rcases le_total x 0 with hx | hx
  · have h := D_le_exp m (4*s*x)
    have hu : Real.exp (4*s*x) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) s_pos.le) hx)
    exact (h.trans hu).trans (le_add_of_nonneg_right (D_nonneg _ _))
  · exact (D_mono m (mul_le_mul_of_nonneg_right hd hx)).trans (le_add_of_nonneg_left zero_le_one)

theorem perturbed_gain (q : Profile) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ m ≥ N, ∀ {ι : Type*} [Fintype ι] (μ : Weights ι)
      (X Y d e : ι → ι → ℝ) (E : ι → ι → Prop) [DecidableRel E],
      Gram X → Gram Y → (∀ i j, Y i j ∈ q.second) →
      (∀ i j, |d i j-1| ≤ κ) → (∀ i j, |e i j-1| ≤ κ) →
      μ.avg (fun i j => D m (d i j*X i j) + D m (e i j*Y i j)) ≤ C →
      μ.avg (fun i j => if E i j then 0 else 1) ≤ κ →
      1 - ε ≤ μ.avg (fun i j => if E i j then
        q.gain m (d i j*X i j) (e i j*Y i j) else 0) := by
  obtain ⟨N, k, hk, H⟩ := odd_power_gain q (C := 2+C) (by linarith) hε
  refine ⟨N, min k (1-4*s), lt_min hk (by linarith [s_bounds.2]), ?_⟩
  intro m hm ι inst μ X Y d e E dec hx hy hy' hd he hbound hbad
  apply H m hm μ X Y d e E hx hy hy' (fun i j => (le_min_iff.mp (hd i j)).1)
    (fun i j => (le_min_iff.mp (he i j)).1) _ (le_min_iff.mp hbad).1
  have lower : ∀ a : ℝ, |a-1| ≤ min k (1-4*s) → 4*s ≤ a := by
    intro a ha
    linarith [(abs_le.mp ((le_min_iff.mp ha).2)).1]
  have h := μ.avg_mono fun i j => add_le_add
    (D_transfer m (X i j) (lower _ (hd i j))) (D_transfer m (Y i j) (lower _ (he i j)))
  rw [Weights.avg_add _ (fun i j => 1 + D m (d i j*X i j)),
    Weights.avg_add _ (fun _ _ => 1), Weights.avg_const,
    Weights.avg_add _ (fun _ _ => 1), Weights.avg_const] at h
  rw [Weights.avg_add] at hbound
  linarith only [h,hbound]

end Overlaps
